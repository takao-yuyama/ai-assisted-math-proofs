import WellNestedWordProblem.CubicalGeometry.ContainedSheetDynamics

/-! The stabilizer of a child chamber in the parent chamber's
action is its ambient stabilizer. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation
open scoped Pointwise
noncomputable section

variable {V U A : Type} [Group A] [MulAction A (V×U)]
local notation "X" => (V×U)

theorem contained_region_stabilizer_image
    (r next : X→X→Prop) (reverse : ∀ {x y},next x y → next y x)
    (oldMoves : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (newMoves : ∀ (g : A) {x y},next x y → next (g • x) (g • y))
    (o : X) (c : ContainedSheetRegions r (reachedSites next o)) :
    let S := reachedSites next o
    let C := MulAction.stabilizer A S
    letI := containedSheetRegionAction r (fun h {_ _}=>oldMoves h) S
    (MulAction.stabilizer C c).map C.subtype=MulAction.stabilizer A c.val.val := by
  intro S C
  let _ := containedSheetRegionAction r (fun h {_ _}=>oldMoves h) S
  ext g
  constructor
  · rintro ⟨h,keeps,rfl⟩
    exact congrArg (fun v : ContainedSheetRegions r S=>v.val.val) (show h • c=c from keeps)
  · intro mem
    have fixes : g • c.val.val=c.val.val := mem
    obtain ⟨x,reads⟩ := c.val.property
    have inC : x∈c.val.val := reads ▸ (show x∈reachedSites r x from ReflTransGen.refl)
    have gX : g • x∈c.val.val := by
      have there : g • x∈g • c.val.val := Set.smul_mem_smul_set inC
      rwa [fixes] at there
    have before : S=reachedSites next x :=
      reached_sites_eq_of_reach next (fun {_ _}=>reverse) (c.property inC)
    have after : S=reachedSites next (g • x) :=
      reached_sites_eq_of_reach next (fun {_ _}=>reverse) (c.property gX)
    have fixed : g∈C := by
      change g • S=S
      calc
        g • S = g • reachedSites next x := congrArg (g • ·) before
        _ = reachedSites next (g • x) := (reached_sites_move next (fun h {_ _}=>newMoves h) g x).symm
        _ = S := after.symm
    let h : C := ⟨g,fixed⟩
    have hFix : h • c=c := Subtype.ext (Subtype.ext fixes)
    exact ⟨h,hFix,rfl⟩

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.contained_region_stabilizer_image
