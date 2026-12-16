import WNPlaneSyllableDecode

/-! Compress a tagged word accepted by an actual well-nested grammar.
The removed vector can be pumped on the original word, at fixed start
and end states. The constant is independent of the tags and states. -/
namespace WNPlane.SyllableParser
open WellNestedMCFG TreeAdjoiningLanguages.HeadFiniteFibers WellNestedWordProblem.ParikhTrees
open SyllableSpans SyllableTrace SyllableRule
variable {A B N M X : Type} [AddCommMonoid M]
variable (G : Grammar A N)

def weighted (φ : Span→M) (s : Span) : ℕ×M := (1,φ s)

private theorem length_cost (φ : Span→M) (k : X→Span) (w : List X) :
    (WellNestedWordProblem.MCFG.value (fun x => weighted φ (k x)) w).1=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => change 1+(WellNestedWordProblem.MCFG.value (fun x => weighted φ (k x)) w).1=w.length+1; rw [ih,Nat.add_comm]

private theorem zero_fork {f : B→A} {edge : B→Trace} (φ : Span→M) {a l r : Label G}
    (h : Fork G f edge a l r) : nodeValue G φ a=0 := by cases h <;> rfl

private theorem tree_cost [Finite B] (f : B→A) (edge : B→Trace) (φ : Span→M)
    (t : TreeAdjoiningLanguages.HeadFiniteFibers.Tree (Label G)) (ok : TreeAdjoiningLanguages.HeadFiniteFibers.Valid (grammar G f edge) t) :
    (treeWeight (nodeValue G (weighted φ)) t).1≤literalCap G*nodes t := by
  induction t with
  | leaf a x y =>
    have v := ok.1
    rw [show treeWeight (nodeValue G (weighted φ)) (.leaf a x y)=nodeValue G (weighted φ) a by simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,labels]]
    change _≤literalCap G*1
    rw [Nat.mul_one]
    cases v with
    | literals s small =>
      change (WellNestedWordProblem.MCFG.value (weighted φ) (s.map mark)).1≤_
      have eq : (WellNestedWordProblem.MCFG.value (weighted φ) (s.map mark)).1=(s.map mark).length := length_cost φ id _
      rw [eq,List.length_map]; exact small
    | empty => exact Nat.zero_le _
  | fork a l r il ir =>
    have zero := zero_fork G (weighted φ) ok.1
    have eq : treeWeight (nodeValue G (weighted φ)) (.fork a l r)=
        treeWeight (nodeValue G (weighted φ)) l + treeWeight (nodeValue G (weighted φ)) r := by
      simp [treeWeight,WellNestedWordProblem.ParikhTrees.total,labels,zero]
    rw [eq]
    change (_:ℕ)+_≤literalCap G*(1+nodes l+nodes r)
    have hl := il ok.2.1; have hr := ir ok.2.2
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega

private theorem output [Finite B] {f : B→A} {edge : B→Trace} {φ : Span→M} {tr : Trace} {x : M}
    (H : Model G f edge φ (name G G.start [tr]) x) :
    ∃w∈(liftGrammar G f).language,word edge w=tr ∧ WellNestedWordProblem.MCFG.value (charges φ edge) w=x := by
  obtain ⟨ws,d,e,eq⟩ := decode G f edge φ H
  have len : ws.length=1 := by simpa [liftGrammar,G.start_arity] using d.arity
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp len
  have root := pack_inj e
  exact ⟨w,d,(List.cons.inj root).1,by simpa using eq⟩

theorem compressed_words [Finite N] (wn : G.WellNested) :
    ∃C:ℕ,∀(B : Type) [Finite B] (f : B→A) (edge : B→Trace)
      (_good : ∀b,edge b≠.bad→SyllableTrace.Valid (edge b)) (φ : Span→M) (w : List B)
      (_lang : w∈(liftGrammar G f).language) (_ok : word edge w≠.bad),
      ∃u∈(liftGrammar G f).language,word edge u=word edge w ∧
        u.length≤C*(weight (mark (word edge w))+1) ∧ ∃v:ℕ×M,
        WellNestedWordProblem.MCFG.value (charges (weighted φ) edge) w=WellNestedWordProblem.MCFG.value (charges (weighted φ) edge) u+v ∧
        ∀n:ℕ,∃z∈(liftGrammar G f).language,word edge z=word edge w ∧
          WellNestedWordProblem.MCFG.value (charges (weighted φ) edge) z=WellNestedWordProblem.MCFG.value (charges (weighted φ) edge) w+n • v := by
  classical
  let _ : Fintype (Kind G) := Fintype.ofFinite _
  let names := (Finset.univ : Finset (Kind G)).toList
  obtain ⟨C,all⟩ := SyllableTree.binary_compression (M:=ℕ×M) names (by intro; simp [names]) (bound G)
  refine ⟨literalCap G*C,?_⟩
  intro B _ f edge good φ w accepted ok
  let fees := weighted φ
  have H := forward G f edge fees wn good (ws:=[w]) accepted (fun x h => (List.mem_singleton.mp h) ▸ ok)
  obtain ⟨t,valid,tag,wt⟩ := H
  have atRoot : TreeAdjoiningLanguages.HeadFiniteFibers.tag t=name G G.start [word edge w] := tag
  have total : treeWeight (nodeValue G fees) t=WellNestedWordProblem.MCFG.value (charges fees edge) w := by simpa using wt
  obtain ⟨s,sv,st,slen,v,eq,add⟩ := all (grammar G f edge) (nodeValue G fees) (local_tree G) t valid
  obtain ⟨u,mem,tr,money⟩ := output G (φ:=fees) ⟨s,sv,st.trans atRoot,rfl⟩
  have sz := tree_cost G f edge φ s sv
  rw [←money] at sz
  change (WellNestedWordProblem.MCFG.value (fun x => weighted φ (mark (edge x))) u).1≤_ at sz
  rw [length_cost] at sz
  have root : SyllableTree.width t=weight (mark (word edge w)) := by
    unfold SyllableTree.width; rw [atRoot]; simp [name,pack,amount,weight]
  rw [root] at slen
  refine ⟨u,mem,tr,sz.trans (by rw [Nat.mul_assoc]; gcongr),v,?_,?_⟩
  · rw [←total,eq,money]
  · intro n
    obtain ⟨z,zv,zt,zw⟩ := add n
    obtain ⟨z',mz,tz,wz⟩ := output G (φ:=fees) ⟨z,zv,zt.trans atRoot,rfl⟩
    exact ⟨z',mz,tz,wz.trans (zw.trans (congrArg (· + n • v) total))⟩

#print axioms compressed_words
end WNPlane.SyllableParser
