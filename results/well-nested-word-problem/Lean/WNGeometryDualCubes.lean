import WNGeometryCoarseHelly
import WNGeometryVertexQuasiconvex

/-! Cubes in the orientation graph are the families of all independent
flips of a finite collection of walls. Distinct nonopposite halfspaces
appearing anywhere in one cube meet. Opposite sides are adjacent in the
ordinary Cayley graph, so thickening each side by one makes the entire
collection pairwise intersect. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)}

def flipChoice (v:Orientation seeds) (F:Finset (Set G)) (U:Set G) : Prop :=
  (U∈v.chosen ∧ U∉F) ∨ Uᶜ∈F

/-- A cubical cell is a set of vertices with all its Boolean flip patterns. -/
def IsDualCube (C:Finset (Orientation seeds)) : Prop :=
  ∃v∈C,∃F:Finset (Set G),(∀U∈F,U∈v.chosen) ∧
    (∀S:Finset (Set G),S⊆F → ∃u∈C,∀U,U∈u.chosen ↔ flipChoice v S U) ∧
    (∀u∈C,∃S:Finset (Set G),S⊆F ∧ ∀U,U∈u.chosen ↔ flipChoice v S U)

def used (C:Finset (Orientation seeds)) : Set (Set G) := {U | ∃u∈C,U∈u.chosen}

theorem cube_pair {C:Finset (Orientation seeds)} (cube:IsDualCube C) {U V:Set G}
    (hU:U∈used C) (hV:V∈used C) (notOpp:U≠Vᶜ) : ∃p∈U,p∈V := by
  classical
  obtain ⟨o,orig,F,valid,flip,all⟩ := cube
  let S := F.filter (fun W=>W=Uᶜ ∨ W=Vᶜ)
  obtain ⟨both,_,chosen⟩ := flip S (Finset.filter_subset ..)
  have place (A:Set G) (mem:A∈used C) (one:A=U ∨ A=V) : A∈both.chosen := by
    obtain ⟨u,hu,ua⟩ := mem
    obtain ⟨old,sub,selections⟩ := all u hu
    have diff : A≠Aᶜ := by
      intro eq; have n := (u.opposite A (u.contained ua)).mp (eq ▸ ua); exact n ua
    apply (chosen A).mpr
    rcases (selections A).mp ua with ⟨source,_⟩|switched
    · left; refine ⟨source,?_⟩; intro hit
      have conflict := (Finset.mem_filter.mp hit).2
      rcases one with rfl|rfl
      · exact conflict.elim diff notOpp
      · exact conflict.elim (fun eq=>notOpp (by simpa using congrArg Compl.compl eq.symm)) diff
    · right; apply Finset.mem_filter.mpr
      exact ⟨sub switched,one.elim (fun h=>.inl (congrArg Compl.compl h)) (fun h=>.inr (congrArg Compl.compl h))⟩
  exact both.coherent U (place U hU (.inl rfl)) V (place V hV (.inr rfl))

private theorem complementary_touch (m:Marking ev) (U:Set G) (a b:G) (inside:a∈U) (outside:b∉U) :
    ∃x:G,NearSet (wordDistance m) 1 x U ∧ NearSet (wordDistance m) 1 x Uᶜ := by
  obtain ⟨s,s0,sb,_⟩ := OrdinaryHyperbolicity.geodesic m a b
  have initial : s.v 0∈U := by change s.first∈U; rw [s0]; exact inside
  have final : s.v s.n∉U := by change s.last∉U; rw [sb]; exact outside
  have crossed (j:Nat) (jn:j≤s.n) (stop:s.v j∉U) : ∃l,l < j ∧ s.v l∈U ∧ s.v (l+1)∉U := by
    induction j with
    | zero => exact (stop initial).elim
    | succ j ih =>
      by_cases yes:s.v j∈U
      · exact ⟨j,by omega,yes,stop⟩
      · obtain ⟨l,lj,first,last⟩ := ih (by omega) yes; exact ⟨l,by omega,first,last⟩
  obtain ⟨l,len,yes,no⟩ := crossed s.n le_rfl final
  exact ⟨s.v l,⟨s.v l,yes,by rw [(wordDistance m).refl]; omega⟩,
    ⟨s.v (l+1),no,by rw [s.iso l (l+1) (by omega) (by omega)]; omega⟩⟩

theorem cube_near_pairs (m:Marking ev) {C:Finset (Orientation seeds)} (cube:IsDualCube C)
    {U V:Set G} (u:U∈used C) (v:V∈used C) : ∃x:G,NearSet (wordDistance m) 1 x U ∧ NearSet (wordDistance m) 1 x V := by
  by_cases same:U=Vᶜ
  · obtain ⟨q,_,vq⟩ := v; obtain ⟨y,yes,_⟩ := q.coherent V vq V vq
    obtain ⟨p,_,up⟩ := u; obtain ⟨x,no,_⟩ := p.coherent U up U up
    rw [same] at no ⊢
    obtain ⟨z,a,b⟩ := complementary_touch m V y x yes no
    exact ⟨z,b,a⟩
  · obtain ⟨x,a,b⟩ := cube_pair cube u v same
    have trivial : (wordDistance m).d x x≤1 := by rw [(wordDistance m).refl]; omega
    exact ⟨x,⟨x,a,trivial⟩,x,b,trivial⟩

#print axioms cube_near_pairs
end WellNestedWordProblem.Geometry.Walls
