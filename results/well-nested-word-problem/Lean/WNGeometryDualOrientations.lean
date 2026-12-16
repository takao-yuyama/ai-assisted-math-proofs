import WNGeometryWallLocalFiniteness

/-! Principal and consistent orientations of the actual translated
wall halfspaces. Stabilizing any orientation in the principal component
uniformly bounds the number of walls separating orbit points. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
variable {G:Type} [GroupLaw G]
attribute [local instance] Electric.Combing.toGroup

@[simp] theorem shift_one (U:Set G) : shifted 1 U=U := by ext x; change (1:G)⁻¹*x∈U ↔ x∈U; simp

theorem shift_shift (g h:G) (U:Set G) : shifted g (shifted h U)=shifted (g*h) U := by
  ext x; change h⁻¹*(g⁻¹*x)∈U ↔ (g*h)⁻¹*x∈U; simp [mul_assoc]

@[simp] theorem shift_inv_shift (g:G) (U:Set G) : shifted g⁻¹ (shifted g U)=U := by rw [shift_shift]; simp
@[simp] theorem shift_shift_inv (g:G) (U:Set G) : shifted g (shifted g⁻¹ U)=U := by rw [shift_shift]; simp

theorem closed_compl (seeds:List (Set G)) {U:Set G} (h:U∈orbits seeds) : Uᶜ∈orbits seeds := by
  obtain ⟨A,hA,g,rfl|rfl⟩ := h
  · exact ⟨A,hA,g,.inr rfl⟩
  · exact ⟨A,hA,g,.inl (by simp)⟩

/-- One coherent choice of halfspace from each unordered wall. -/
structure Orientation (seeds:List (Set G)) where
  chosen : Set (Set G)
  contained : chosen⊆orbits seeds
  opposite : ∀U∈orbits seeds,Uᶜ∈chosen ↔ U∉chosen
  coherent : ∀U∈chosen,∀V∈chosen,∃x:G,x∈U ∧ x∈V

def principal (seeds:List (Set G)) (x:G) : Orientation seeds where
  chosen := {U | U∈orbits seeds ∧ x∈U}
  contained := fun _ h=>h.1
  opposite U hu := by change (Uᶜ∈orbits seeds ∧ x∉U) ↔ ¬(U∈orbits seeds ∧ x∈U); simp [hu,closed_compl seeds hu]
  coherent _ h _ k := ⟨x,h.2,k.2⟩

variable {seeds:List (Set G)}

def Orientation.adjacent (a b:Orientation seeds) := ∃U:Set G,
  a.chosen\b.chosen={U} ∧ b.chosen\a.chosen={Uᶜ}

def Orientation.finiteDifference (a b:Orientation seeds) := (a.chosen\b.chosen).Finite ∧ (b.chosen\a.chosen).Finite

theorem Orientation.finite_refl (a:Orientation seeds) : a.finiteDifference a := by simp [Orientation.finiteDifference]

theorem Orientation.finite_trans {a b c:Orientation seeds} (x:a.finiteDifference b) (y:b.finiteDifference c) :
    a.finiteDifference c := by
  have diff {P Q R:Set (Set G)} (h:(P\Q).Finite) (k:(Q\R).Finite) : (P\R).Finite := by
    apply (h.union k).subset
    rintro U ⟨hu,notR⟩
    by_cases middle:U∈Q
    · exact .inr ⟨middle,notR⟩
    · exact .inl ⟨hu,middle⟩
  exact ⟨diff x.1 y.1,diff y.2 x.2⟩

theorem Orientation.finite_of_path {a b:Orientation seeds} (p:Relation.ReflTransGen Orientation.adjacent a b) :
    a.finiteDifference b := by
  induction p with
  | refl => exact a.finite_refl
  | tail _ e ih => obtain ⟨U,h,k⟩ := e; exact Orientation.finite_trans ih ⟨h ▸ Set.finite_singleton _,k ▸ Set.finite_singleton _⟩

def orientationStabilizer (v:Orientation seeds) : Subgroup G where
  carrier := {g | ∀U:Set G,shifted g U∈v.chosen ↔ U∈v.chosen}
  one_mem' := by intro U; rw [shift_one]
  mul_mem' := by
    rintro g h hg hh U; rw [←shift_shift]; exact (hg _).trans (hh _)
  inv_mem' := by
    rintro g hg U
    have e := hg (shifted g⁻¹ U)
    rwa [shift_shift_inv,iff_comm] at e

/-- Orbit-point separation is uniformly bounded even across *all*
pairs of elements in a fixed orientation stabilizer. -/
theorem stabilizer_bound (v:Orientation seeds) (fin:(principal seeds 1).finiteDifference v) :
    ∃N,∀x∈orientationStabilizer v,∀y∈orientationStabilizer v,∀S:Finset (Set G),
      (∀U∈S,U∈orbits seeds ∧ x∈U ∧ y∉U) → S.card≤N := by
  classical
  let L := fin.1.toFinset
  let R := fin.2.toFinset
  refine ⟨L.card+R.card,?_⟩
  intro x hx y hy S sep
  let left := L.image (shifted x)
  let right := R.image (shifted y)
  have lshift (g:G) (A:Set G) : (1:G)∈shifted g⁻¹ A ↔ g∈A := by change (g⁻¹)⁻¹*1∈A ↔ g∈A; simp
  have cover : S⊆left∪right := by
    intro U hU
    obtain ⟨isWall,px,ny⟩ := sep U hU
    by_cases chosen:U∈v.chosen
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨shifted y⁻¹ U,?_,shift_shift_inv ..⟩
      apply fin.2.mem_toFinset.mpr
      refine ⟨(show y⁻¹∈orientationStabilizer v from (orientationStabilizer v).inv_mem hy) U |>.mpr chosen,?_⟩
      intro member; exact ny ((lshift y U).mp member.2)
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨shifted x⁻¹ U,?_,shift_shift_inv ..⟩
      apply fin.1.mem_toFinset.mpr
      constructor
      · exact ⟨shift_orbit seeds x⁻¹ isWall,(lshift x U).mpr px⟩
      · exact fun selected=>chosen (((orientationStabilizer v).inv_mem hx) U |>.mp selected)
  exact (Finset.card_le_card cover).trans <| (Finset.card_union_le ..).trans <|
    Nat.add_le_add Finset.card_image_le Finset.card_image_le

theorem fixed_vertex_bound (v:Orientation seeds) (path:Relation.ReflTransGen Orientation.adjacent (principal seeds 1) v) :
    ∃N,∀x∈orientationStabilizer v,∀y∈orientationStabilizer v,∀S:Finset (Set G),
      (∀U∈S,U∈orbits seeds ∧ x∈U ∧ y∉U) → S.card≤N :=
  stabilizer_bound v (Orientation.finite_of_path path)

#print axioms fixed_vertex_bound
end WellNestedWordProblem.Geometry.Walls
