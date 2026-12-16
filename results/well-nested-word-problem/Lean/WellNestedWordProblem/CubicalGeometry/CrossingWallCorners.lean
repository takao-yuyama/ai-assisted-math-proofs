import WellNestedWordProblem.CubicalGeometry.OrientedSquareWalls

/-! On the dual, any two crossing walls complete a square whenever
their flips are both available at a vertex. This follows directly
from consistency of the orientation with both flips. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}

theorem chosen_after_discard {x y : Orientation seeds} (e : (dualGraph seeds).Adj x y) (U : Set A) :
    U∈y.chosen ↔ (U∈x.chosen ∧ U≠discardedHalfspace e) ∨ U=(discardedHalfspace e)ᶜ := by
  classical
  have old : (U∈x.chosen ∧ U∉y.chosen) ↔ U=discardedHalfspace e := by
    change U∈x.chosen\y.chosen ↔ U=discardedHalfspace e
    rw [discarded_difference e,Set.mem_singleton_iff]
  have new : (U∈y.chosen ∧ U∉x.chosen) ↔ U=(discardedHalfspace e)ᶜ := by
    change U∈y.chosen\x.chosen ↔ U=(discardedHalfspace e)ᶜ
    rw [discarded_reverse_difference e,Set.mem_singleton_iff]
  tauto

private theorem adjacent_of_one_choice {a b : Orientation seeds} {U : Set A}
    (chosen : U∈a.chosen) (other : Uᶜ∉a.chosen)
    (read : ∀ S : Set A,S∈b.chosen ↔ (S∈a.chosen ∧ S≠U) ∨ S=Uᶜ) :
    (dualGraph seeds).Adj a b := by
  classical
  refine ⟨U,?_,?_⟩
  · ext S
    change (S∈a.chosen ∧ S∉b.chosen) ↔ S=U
    rw [read]
    by_cases eq : S=U
    · subst S
      simp [chosen,show U≠Uᶜ from fun h=>other (h ▸ chosen)]
    · simp only [eq,iff_false]
      tauto
  · ext S
    change (S∈b.chosen ∧ S∉a.chosen) ↔ S=Uᶜ
    rw [read]
    by_cases eq : S=Uᶜ
    · subst S; simp [other]
    · simp only [eq,or_false,iff_false]
      tauto

theorem square_of_intersecting_opposite_choices {x y z : Vertices seeds}
    (xy : (dualGraph seeds).Adj x.val y.val) (xz : (dualGraph seeds).Adj x.val z.val)
    (different : discardedHalfspace xy≠discardedHalfspace xz)
    (both : ((discardedHalfspace xy)ᶜ∩(discardedHalfspace xz)ᶜ).Nonempty) :
    ∃ w : Vertices seeds,(dualGraph seeds).Adj y.val w.val ∧ (dualGraph seeds).Adj z.val w.val ∧ x≠w := by
  classical
  let U := discardedHalfspace xy
  let V := discardedHalfspace xz
  have u : U∈x.val.chosen := (discarded_mem_of_edge xy).1
  have v : V∈x.val.chosen := (discarded_mem_of_edge xz).1
  have inU := x.val.contained u
  have inV := x.val.contained v
  have noU : Uᶜ∉x.val.chosen := fun h => (x.val.opposite U inU).mp h u
  have noV : Vᶜ∉x.val.chosen := fun h => (x.val.opposite V inV).mp h v
  have uy : Uᶜ∈y.val.chosen := (y.val.opposite U inU).mpr (discarded_mem_of_edge xy).2
  have vz : Vᶜ∈z.val.chosen := (z.val.opposite V inV).mpr (discarded_mem_of_edge xz).2
  have U_Vc : U≠Vᶜ := fun eq => noV (eq ▸ u)
  have V_Uc : V≠Uᶜ := fun eq => noU (eq ▸ v)
  have U_Uc : U≠Uᶜ := fun eq => noU (eq ▸ u)
  have V_Vc : V≠Vᶜ := fun eq => noV (eq ▸ v)
  have oppNe : Uᶜ≠Vᶜ := fun eq => different (by simpa using congrArg Compl.compl eq)
  let pick (S : Set A) := (S∈x.val.chosen ∧ S≠U ∧ S≠V) ∨ S=Uᶜ ∨ S=Vᶜ
  have staysY {S : Set A} (h : S∈x.val.chosen) (n : S≠U) : S∈y.val.chosen :=
    (chosen_after_discard xy S).mpr (.inl ⟨h,n⟩)
  have staysZ {S : Set A} (h : S∈x.val.chosen) (n : S≠V) : S∈z.val.chosen :=
    (chosen_after_discard xz S).mpr (.inl ⟨h,n⟩)
  let w : Orientation seeds := {
    chosen := pick
    contained := by
      rintro S (⟨h,_,_⟩|rfl|rfl)
      · exact x.val.contained h
      · exact closed_compl _ inU
      · exact closed_compl _ inV
    opposite := by
      intro S mem
      change pick Sᶜ ↔ ¬pick S
      by_cases sU : S=U
      · subst S; simp [pick,U_Uc,U_Vc]
      by_cases sV : S=V
      · subst S; simp [pick,V_Vc,V_Uc]
      by_cases uS : S=Uᶜ
      · subst S; simp [pick,U_Uc,U_Vc]
      by_cases vS : S=Vᶜ
      · subst S; simp [pick,V_Vc,V_Uc]
      have tU : Sᶜ≠U := fun e => uS (by simpa using congrArg Compl.compl e)
      have tV : Sᶜ≠V := fun e => vS (by simpa using congrArg Compl.compl e)
      have tUc : Sᶜ≠Uᶜ := fun e => sU (by simpa using congrArg Compl.compl e)
      have tVc : Sᶜ≠Vᶜ := fun e => sV (by simpa using congrArg Compl.compl e)
      simp [pick,sU,sV,uS,vS,tU,tV,tUc,tVc,x.val.opposite S mem]
    coherent := by
      rintro S (⟨hs,su,sv⟩|rfl|rfl) T (⟨ht,tu,tv⟩|rfl|rfl)
      · exact x.val.coherent S hs T ht
      · exact y.val.coherent S (staysY hs su) Uᶜ uy
      · exact z.val.coherent S (staysZ hs sv) Vᶜ vz
      · exact y.val.coherent Uᶜ uy T (staysY ht tu)
      · exact y.val.coherent Uᶜ uy Uᶜ uy
      · exact both
      · exact z.val.coherent Vᶜ vz T (staysZ ht tv)
      · obtain ⟨k,hk,lk⟩ := both
        exact ⟨k,lk,hk⟩
      · exact z.val.coherent Vᶜ vz Vᶜ vz }
  have fromY (S : Set A) : S∈w.chosen ↔ (S∈y.val.chosen ∧ S≠V) ∨ S=Vᶜ := by
    rw [chosen_after_discard xy S]
    change pick S ↔ (((S∈x.val.chosen ∧ S≠U) ∨ S=Uᶜ) ∧ S≠V) ∨ S=Vᶜ
    by_cases eq : S=Uᶜ
    · subst S
      simp [pick,V_Uc.symm]
    · simp [pick,eq,and_assoc]
  have fromZ (S : Set A) : S∈w.chosen ↔ (S∈z.val.chosen ∧ S≠U) ∨ S=Uᶜ := by
    rw [chosen_after_discard xz S]
    change pick S ↔ (((S∈x.val.chosen ∧ S≠V) ∨ S=Vᶜ) ∧ S≠U) ∨ S=Uᶜ
    by_cases eq : S=Vᶜ
    · subst S
      simp [pick,U_Vc.symm]
    · simp only [pick,eq,or_false]
      tauto
  have vy := staysY v (show V≠U from different.symm)
  have uz := staysZ u (show U≠V from different)
  have yw := adjacent_of_one_choice vy (fun h => (y.val.opposite V inV).mp h vy) fromY
  have zw := adjacent_of_one_choice uz (fun h => (z.val.opposite U inU).mp h uz) fromZ
  refine ⟨⟨w,x.property.trans (xy.reachable.trans yw.reachable)⟩,yw,zw,?_⟩
  intro eq
  have value : x.val=w := congrArg Subtype.val eq
  have chosen : U∈w.chosen := value ▸ u
  change pick U at chosen
  rcases chosen with ⟨_,bad,_⟩|bad|bad
  · exact bad rfl
  · exact U_Uc bad
  · exact U_Vc bad

theorem opposite_choices_intersect_in_square {x y z w : Vertices seeds}
    (xy : (dualGraph seeds).Adj x.val y.val) (yw : (dualGraph seeds).Adj y.val w.val)
    (xz : (dualGraph seeds).Adj x.val z.val) (zw : (dualGraph seeds).Adj z.val w.val)
    (different : y≠z) (diagonal : x≠w) :
    ((discardedHalfspace xy)ᶜ∩(discardedHalfspace xz)ᶜ).Nonempty := by
  obtain ⟨left,right⟩ := parallel_square_edges_discard_same_halfspace xy yw xz zw different diagonal
  have outside₁ : discardedHalfspace xy∉w.val.chosen := left ▸ (discarded_mem_of_edge zw).2
  have outside₂ : discardedHalfspace xz∉w.val.chosen := right ▸ (discarded_mem_of_edge yw).2
  exact w.val.coherent _
    ((w.val.opposite _ (x.val.contained (discarded_mem_of_edge xy).1)).mpr outside₁) _
    ((w.val.opposite _ (x.val.contained (discarded_mem_of_edge xz).1)).mpr outside₂)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.square_of_intersecting_opposite_choices
