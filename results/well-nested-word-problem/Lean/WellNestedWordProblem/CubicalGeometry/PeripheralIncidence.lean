import WellNestedWordProblem.CubicalGeometry.PeripheralEdgeNear
import WellNestedWordProblem.CubicalGeometry.MixedNeighborhoods
import WellNestedWordProblem.CubicalGeometry.LongFillings

/-! On a relative geodesic with endpoints in a cell group, long
peripheral letters have infinite stabilizer intersection with that
cell group. Such a letter admits every prescribed surgery by an
incident filling while staying in the cell group. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I J : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G} {H : J→Subgroup G}

theorem peripheral_edge_incident [Fintype I] [Fintype J] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (qh : ∀j,IsQuasiconvex m (H j) S)
    (am : ∀i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃B : Nat,∀(j : J) (a : TaggedArc m P),a.path.first∈H j → a.path.last∈H j → ∀(u : Coset P) (i : Nat),
      i<a.path.n → a.tag i=some u → B<(wordDistance m).d (a.path.v i) (a.path.v (i+1)) →
      Infinite (MulAction.stabilizer G u⊓H j : Subgroup G) := by
  obtain ⟨L,R,near_⟩ := peripheral_edge_near C Q S hyp qc am
  obtain ⟨M,apart⟩ := mixed_neighborhoods m P H R
  refine ⟨max L M,?_⟩
  intro j a src dst u i hi tag long
  obtain ⟨⟨x,hx,dx⟩,⟨y,hy,dy⟩⟩ := near_ (H j : Set G) (qh j) a src dst u i hi tag ((Nat.le_max_left ..).trans_lt long)
  have e := a.step i hi
  rw [tag] at e
  let v := representative H j 1
  have fix : MulAction.stabilizer G v=H j := by
    ext g
    rw [MulAction.mem_stabilizer_iff,fixes_rep]
    simp
  have mem (t : G) (ht : t∈H j) : representative H j t=v := by
    apply congrArg (Coset.mk j)
    simpa only [one_mul] using QuotientGroup.mk_mul_of_mem (1:G) ht
  by_contra! finite
  have cap := apart u v (fix ▸ finite) _ _ ⟨_,e.1,((wordDistance m).refl _).le.trans (Nat.zero_le _)⟩
    ⟨x,mem x hx,dx⟩ ⟨_,e.2,((wordDistance m).refl _).le.trans (Nat.zero_le _)⟩ ⟨y,mem y hy,dy⟩
  exact (Nat.not_lt_of_ge (cap.trans (Nat.le_max_right ..))) long

theorem pull_incidence (P : I→Subgroup G) (i : I) (x : G) (H : Subgroup G)
    (live : Infinite (MulAction.stabilizer G (representative P i x)⊓H : Subgroup G)) :
    Infinite (P i⊓H.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) := by
  let U : Subgroup G := MulAction.stabilizer G (representative P i x)⊓H
  let V : Subgroup G := P i⊓H.map (MulAut.conj x⁻¹).toMonoidHom
  let f (z : U) : V := ⟨x⁻¹*z.val*x,
    (fixes_rep P i x z.val).mp (MulAction.mem_stabilizer_iff.mp z.property.1),
    ⟨z.val,z.property.2,by simp⟩⟩
  exact Infinite.of_injective f (fun p q eq => Subtype.ext (by
    have h := congrArg (fun z : V => x*z.val*x⁻¹) eq
    simpa [f,mul_assoc] using h))

#print axioms peripheral_edge_incident
end WellNestedWordProblem.CubicalGeometry.Depth
