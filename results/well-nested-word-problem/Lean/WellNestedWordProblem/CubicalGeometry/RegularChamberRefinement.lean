import WellNestedWordProblem.CubicalGeometry.LiftedCubeRigidity
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexQuotientSheets

/-! A normal finite-index subgroup at each chamber orbit supplies
regular lifts of a uniform degree. The extra coordinate is constant
on the edges of an already glued component. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {Q X : Type} [Group Q] [MulAction Q X]

abbrev SheetRegions (r : X→X→Prop) := Set.range (reachedSites r)

def sheetRegion (r : X→X→Prop) (x : X) : SheetRegions r :=
  ⟨reachedSites r x,⟨x,rfl⟩⟩

@[instance_reducible] def sheetRegionAction (r : X→X→Prop)
    (moves : ∀ (g : Q) {x y},r x y → r (g • x) (g • y)) :
    MulAction Q (SheetRegions r) where
  smul g c := ⟨g • c.val,by
    obtain ⟨p,read⟩ := c.property
    exact ⟨g • p,(reached_sites_move r (fun h {_ _}=>moves h) g p).trans (congrArg (g • ·) read)⟩⟩
  one_smul c := Subtype.ext (one_smul Q c.val)
  mul_smul g h c := Subtype.ext (mul_smul g h c.val)

theorem sheet_region_moves (r : X→X→Prop) (moves : ∀ (g : Q) {x y},r x y → r (g • x) (g • y))
    (g : Q) (x : X) :
    letI := sheetRegionAction r (fun h {_ _}=>moves h)
    sheetRegion r (g • x)=g • sheetRegion r x :=
  Subtype.ext (reached_sites_move r (fun h {_ _}=>moves h) g x)

theorem sheet_region_const_on_edge (r : X→X→Prop) (reverse : ∀ {x y},r x y → r y x)
    {x y : X} (edge : r x y) : sheetRegion r x=sheetRegion r y :=
  Subtype.ext (reached_sites_eq_of_reach r (fun {_ _}=>reverse) (ReflTransGen.single edge))

theorem sheet_region_orbits_finite (r : X→X→Prop)
    (moves : ∀ (g : Q) {x y},r x y → r (g • x) (g • y))
    (bank : HasOrbitBank (⊤ : Subgroup Q) (Set.univ : Set X)) :
    letI := sheetRegionAction r (fun h {_ _}=>moves h)
    Finite (Orbit Q (SheetRegions r)) := by
  let _ := sheetRegionAction r (fun h {_ _}=>moves h)
  obtain ⟨I,fin,rep,read⟩ := bank
  let _ : Finite I := fin
  refine Finite.of_surjective (fun i=>vertexClass Q (sheetRegion r (rep i))) ?_
  intro orbit
  obtain ⟨c,rfl⟩ := Quotient.mk_surjective orbit
  obtain ⟨x,atX⟩ := c.property
  have actual : sheetRegion r x=c := Subtype.ext atX
  obtain ⟨i,g,hit⟩ := read.symm ▸ (Set.mem_univ x)
  have atClass : vertexClass Q (sheetRegion r x)=vertexClass Q (sheetRegion r (rep i)) := by
    rw [←hit,sheet_region_moves r (fun h {_ _}=>moves h) g.val,vertex_class_smul]
  exact ⟨i,atClass.symm.trans (congrArg (vertexClass Q) actual)⟩

theorem regular_chamber_refinement (r : X→X→Prop)
    (moves : ∀ (g : Q) {x y},r x y → r (g • x) (g • y))
    (reverse : ∀ {x y},r x y → r y x)
    (bank : HasOrbitBank (⊤ : Subgroup Q) (Set.univ : Set X)) :
    letI := sheetRegionAction r (fun h {_ _}=>moves h)
    ∀ K : ∀ i : Orbit Q (SheetRegions r),FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out),
      ∃ d : ℕ,0<d ∧ ∃ ρ : Q→X→Equiv.Perm (Fin d),
        (∀ x,ρ 1 x=1) ∧ (∀ (g h : Q) x,ρ (g*h) x=ρ g (h • x)*ρ h x) ∧
        (∀ g x y,r x y → ρ g x=ρ g y) ∧
        ∀ g x s,ρ g x s=s ↔ vertexCocycle Q g (sheetRegion r x)∈(K (vertexClass Q (sheetRegion r x))).toSubgroup := by
  classical
  let _ := sheetRegionAction r (fun h {_ _}=>moves h)
  intro K
  let _ : Finite (Orbit Q (SheetRegions r)) := sheet_region_orbits_finite r (fun h {_ _}=>moves h) bank
  let _ := Fintype.ofFinite (Orbit Q (SheetRegions r))
  obtain ⟨d,hd,local_,exact_⟩ := common_degree_regular_actions K
  let ρ (g : Q) (x : X) := vertexSheetAction local_ g (sheetRegion r x)
  refine ⟨d,hd,ρ,fun x=>vertex_sheet_action_one local_ (sheetRegion r x),?_,?_,?_⟩
  · intro g h x
    change vertexSheetAction local_ (g*h) (sheetRegion r x)=
      vertexSheetAction local_ g (sheetRegion r (h • x))*vertexSheetAction local_ h (sheetRegion r x)
    rw [sheet_region_moves r (fun a {_ _}=>moves a),vertex_sheet_action_mul]
  · intro g x y edge
    change vertexSheetAction local_ g (sheetRegion r x)=vertexSheetAction local_ g (sheetRegion r y)
    rw [sheet_region_const_on_edge r (fun {_ _}=>reverse) edge]
  · exact fun g x s=>exact_ (vertexClass Q (sheetRegion r x)) (vertexCocycle Q g (sheetRegion r x)) s

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.regular_chamber_refinement
