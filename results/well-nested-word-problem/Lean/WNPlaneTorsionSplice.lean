import WNPlaneFiniteOrbitWord

/-! A torsion representative of a normalizer-action coset can be made
infinite by left multiplication with large powers in two directions.
The bound is uniform in the hypothetical order of the new element. -/
namespace WNPlane.FreeLift
open Axes (push)
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG ShortCoset
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G]

theorem torsion_splice (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (h a b:G) (finite:IsOfFinOrder h) (ia:InfiniteOrder a) (ib:InfiniteOrder b)
    (ab:¬Related a b) (ba:¬Related b (push h a)) : ∃N:ℕ,InfiniteOrder (a^N*b^N*h) := by
  let q := orderOf h
  have qp : 0<q := finite.orderOf_pos
  let I := Fin q × Bool
  let pal (i:I) := push (h^i.1.val) (if i.2 then b else a)
  have live (i:I) : InfiniteOrder (pal i) := by
    apply MullerSchupp.ParentCosets.infinite_conj
    split <;> assumption
  obtain ⟨N,pos,all⟩ := independent_powers tf m wp pal live
  refine ⟨N,?_⟩
  let z := a^N*b^N*h
  intro t tp eq
  have order : z^t=1 := (natPow_project _ _).symm.trans eq
  let n := q*t
  have np : 0<n := Nat.mul_pos qp tp
  have htr : h^n=1 := by change h^(orderOf h*t)=1; rw [pow_mul,pow_orderOf_eq_one,one_pow]
  have ztr : z^n=1 := by change z^(q*t)=1; rw [Nat.mul_comm,pow_mul,order,one_pow]
  let w := orbitWord h a b N 1 n
  apply all (fun _ => N) (fun _ => le_rfl) w
  refine ⟨?_,?_,?_,?_⟩
  · cases hn:n with
    | zero => omega
    | succ j => simp [w,hn,orbitWord]
  · intro g hg
    have mem : g∈orbitWord h a b N (h^0) n := by simpa using hg
    obtain ⟨j,e⟩ := letters h a b N n 0 g mem
    let i : Fin q := ⟨j%q,Nat.mod_lt _ qp⟩
    have repr : h^i.val=h^j := pow_mod_orderOf _ _
    rcases e with e|e
    · refine ⟨((i,false),false),1,by decide,?_⟩
      simpa [pal,orientation,repr] using e
    · refine ⟨((i,true),false),1,by decide,?_⟩
      simpa [pal,orientation,repr] using e
  · have e := join_word h a b N n n (1:G)
    rw [htr,mul_one] at e
    change WellNestedWordProblem.PowerRays.separated (orbitWord h a b N 1 n ++orbitWord h a b N 1 n)
    rw [e]; exact separated_word h a b N pos ab ba _ _
  · have eq := end_product h a b N n (1:G)
    simpa [htr,ztr,z] using eq

#print axioms torsion_splice
end WNPlane.FreeLift
