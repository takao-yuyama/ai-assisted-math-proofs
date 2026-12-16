import WNExchangeIndexedChanges
import WNExchangePaddedModel
import WNExchangeOriginalSwitches

/-! Index the normalized conjugators by the actual residual occurrences,
retaining every original sign, the initial exceptional negative coefficient,
and an explicit uniform radius for all of them. -/
namespace WellNestedWordProblem.Exchange.IndexedCoefficients
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.ExpansionTest WellNestedWordProblem.Exchange.CompiledExpansion WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.PaddedModel
variable {T G : Type} [Group G] {d : Nat}

def original (sg : Fin d→Bool) (c : Fin d→G) := List.ofFn (fun i => (sg i,c i))

theorem positions (x p : G) (xs : List (Bool×G)) : (conjugators x p xs).map Prod.snd=xs.map Prod.fst := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => rcases a with ⟨a,c⟩; simp [conjugators,ih]

theorem size (x p : G) (sg : Fin d→Bool) (c : Fin d→G) : (conjugators x p (original sg c)).length=d := by
  simpa [original] using congrArg List.length (positions x p (original sg c))

def coeff (x p : G) (sg : Fin d→Bool) (c : Fin d→G) (j : Fin d) :=
  (conjugators x p (original sg c))[j.val]'(lt_of_lt_of_eq j.isLt (size x p sg c).symm) |>.1

theorem indexed (x p : G) (sg : Fin d→Bool) (c : Fin d→G) :
    (List.finRange d).map (fun j => (coeff x p sg c j,sg j))=conjugators x p (original sg c) := by
  let Q := conjugators x p (original sg c)
  have signs : Q.map Prod.snd=List.ofFn sg := by simpa [Q,original,List.map_ofFn,Function.comp_def] using positions x p (original sg c)
  have lifted (j : Fin d) : (Q[j.val]'(lt_of_lt_of_eq j.isLt (size x p sg c).symm)).2=sg j := by
    have eq := congrArg (fun xs : List Bool => xs[j.val]?) signs
    have hj : j.val<Q.length := lt_of_lt_of_eq j.isLt (size x p sg c).symm
    change (Q.map Prod.snd)[j.val]?=(List.ofFn sg)[j.val]? at eq
    rw [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem (show j.val<(List.ofFn sg).length by simp)] at eq
    simpa using eq
  apply List.ext_getElem
  · simp [size]
  · intro i hi hj
    apply Prod.ext
    · simp [coeff]
    · simpa using (lifted ⟨i,by simpa using hi⟩).symm

theorem equation (x p : G) (sg : Fin d→Bool) (c : Fin d→G) (z : G) :
    residual (coeff x p sg c) sg z=tailValue (conjugators x p (original sg c)) z := by
  rw [←indexed]; simp [residual,tailValue,List.map_map,Function.comp_def]

theorem radii (e : T→G) (x p : G) (ls : List (Bool×G)) (a b r : Nat) (px : Radius e a p) (hx : Radius e b x)
    (bounds : ∀z∈ls,Radius e r z.2) :
    ∀z∈conjugators x p ls,Radius e (a+(ls.length+1)*(b+r)) z.1 := by
  induction ls generalizing p a with
  | nil => simp [conjugators]
  | cons z ls ih =>
    rcases z with ⟨s,c⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl|tail
    · cases s
      · exact (px.mul hx.inv).mono (by simp; nlinarith)
      · exact px.mono (by simp)
    · have now := px.mul ((signed_radius s hx).mul (bounds (s,c) (by simp)))
      apply (ih _ _ now (fun y hy => bounds y (by simp [hy])) _ tail).mono
      simp [Nat.add_mul]; omega

theorem bound (e : T→G) (x p : G) (sg : Fin d→Bool) (c : Fin d→G) (a b r : Nat) (px : Radius e a p) (hx : Radius e b x)
    (bounded : ∀j,Radius e r (c j)) (i : Fin d) : Radius e (a+(d+1)*(b+r)) (coeff x p sg c i) := by
  have sizes (q) (hq : q∈original sg c) : Radius e r q.2 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq; exact bounded j
  have eq := radii e x p (original sg c) a b r px hx sizes
  simpa [coeff,original] using eq _ (List.getElem_mem (l:=conjugators x p (original sg c)) (n:=i.val) (lt_of_lt_of_eq i.isLt (size x p sg c).symm))

#print axioms indexed
#print axioms bound
end WellNestedWordProblem.Exchange.IndexedCoefficients
