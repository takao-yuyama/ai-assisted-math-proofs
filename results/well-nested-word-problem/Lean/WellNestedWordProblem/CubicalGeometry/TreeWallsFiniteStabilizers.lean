import WellNestedWordProblem.CubicalGeometry.PhysicalWallMultiplicity
import WellNestedWordProblem.MalnormalSpecialQuotients.BoundedTreeAction

/-! Transverse walls control the projection to a tree. A subgroup
with bounded displacement fixes one of its vertex spaces, where
proper wall separation gives finiteness. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W V T : Type} [GroupLaw G] [MulAction G W] [MulAction G V] [MulAction G T]
variable (side : W→V→Bool)

theorem physical_wall_triangle (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (x y z : V) :
    (physicalSeparators side x z).ncard≤
      (physicalSeparators side x y).ncard+(physicalSeparators side y z).ncard := by
  have sub : physicalSeparators side x z⊆physicalSeparators side x y∪physicalSeparators side y z := by
    intro w h
    by_cases e : side w x=side w y
    · exact .inr (fun same => h (e.trans same))
    · exact .inl e
  exact (Set.ncard_le_ncard sub ((finite x y).union (finite y z))).trans (Set.ncard_union_le ..)

omit [GroupLaw G] [MulAction G W] [MulAction G V] in
theorem physical_wall_count_smul [Group G] [MulAction G W] [MulAction G V]
    (natural : ∀ g : G,∀ w : W,∀ x : V,side (g • w) (g • x)=side w x)
    (g : G) (x y : V) :
    (physicalSeparators side (g • x) (g • y)).ncard=(physicalSeparators side x y).ncard := by
  have eq : (MulAction.toPerm g) '' physicalSeparators side x y=physicalSeparators side (g • x) (g • y) := by
    ext w
    constructor
    · rintro ⟨u,old,rfl⟩
      change side (g • u) (g • x)≠side (g • u) (g • y)
      rwa [natural,natural]
    · intro e
      refine ⟨g⁻¹ • w,?_ ,smul_inv_smul g w⟩
      have xread := natural g (g⁻¹ • w) x
      have yread := natural g (g⁻¹ • w) y
      rw [smul_inv_smul] at xread yread
      change side (g⁻¹ • w) x≠side (g⁻¹ • w) y
      rwa [←xread,←yread]
  rw [←eq,Set.ncard_image_of_injective _ (MulAction.toPerm g).injective]

theorem physical_wall_count_translate
    (natural : ∀ g : G,∀ w : W,∀ x : V,side (g • w) (g • x)=side w x)
    (g : G) (x y : V) :
    (physicalSeparators side (g • x) (g • y)).ncard=(physicalSeparators side x y).ncard :=
  physical_wall_count_smul side natural g x y

variable (o : V) {X : SimpleGraph T}

theorem bounded_subgroup_of_wall_tree_is_finite (tree : X.IsTree) (project : V→T)
    (onto : Function.Surjective project) (equivariant : ∀ (g : G) x, project (g • x)=g • project x)
    (isometry : ∀ (g : G) x y, X.dist (g • x) (g • y)=X.dist x y)
    (types : ∀ (g : G) x, ¬X.Adj x (g • x))
    (transverse : ∀ x y, X.dist (project x) (project y)≤(physicalSeparators side x y).ncard)
    (locallyProper : ∀ x (r : ℕ),
      {g : G | g • project x=project x ∧ (physicalSeparators side x (g • x)).ncard≤r}.Finite)
    (natural : ∀ g : G,∀ w : W,∀ x : V,side (g • w) (g • x)=side w x)
    (finite : ∀ x y,(physicalSeparators side x y).Finite) (H : Subgroup G)
    (R : ℕ) (bounded : ∀ h : H, (physicalSeparators side o (h.val • o)).ncard≤R) : Finite H := by
  have below (h : H) : X.dist (project o) (h • project o)≤R := by
    change X.dist (project o) (h.val • project o)≤R
    rw [←equivariant]
    exact (transverse o _).trans (bounded h)
  obtain ⟨t,fixed⟩ := WellNestedWordProblem.MalnormalSpecialQuotients.TreeCenter.bounded_fixed X tree
    (fun (h : H) x y => isometry h.val x y) (fun h x => types h.val x) (project o) R below
  obtain ⟨x,hx⟩ := onto t
  let B := (physicalSeparators side x o).ncard+R+(physicalSeparators side o x).ncard
  have small (h : H) : (physicalSeparators side x (h.val • x)).ncard≤B := by
    calc
      _ ≤ (physicalSeparators side x o).ncard+(physicalSeparators side o (h.val • x)).ncard :=
        physical_wall_triangle side finite x o _
      _ ≤ (physicalSeparators side x o).ncard+
          ((physicalSeparators side o (h.val • o)).ncard+(physicalSeparators side (h.val • o) (h.val • x)).ncard) :=
        Nat.add_le_add_left (physical_wall_triangle side finite o (h.val • o) _) _
      _ ≤ B := by
        rw [physical_wall_count_translate side natural]
        exact Nat.add_le_add_left (Nat.add_le_add_right (bounded h) _) _ |>.trans_eq (Nat.add_assoc ..).symm
  let _ := (locallyProper x B).to_subtype
  let place (h : H) : {g : G | g • project x=project x ∧ (physicalSeparators side x (g • x)).ncard≤B} :=
    ⟨h.val,by rw [hx]; exact fixed h,small h⟩
  apply Finite.of_injective place
  intro a b same
  have valEq : (place a).val=(place b).val := congrArg (fun z => z.val) same
  exact Subtype.ext valEq

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.bounded_subgroup_of_wall_tree_is_finite
