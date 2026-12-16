import WellNestedWordProblem.CubicalGeometry.FilledCellBooleanCharts
import WellNestedWordProblem.CubicalGeometry.LiftedCubeRigidity
import WellNestedWordProblem.CubicalGeometry.CompleteSheetAction
import WellNestedWordProblem.CubicalGeometry.FilledOrbitAction

/-! Closed finite sheet data give a finite quotient. If every
lifted cube of the sheets has trivial setwise stabilizer, its
kernel has trivial intersection with each original cell image. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths
open scoped Pointwise Classical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal]

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
variable (loops : CubicalOrbitLoops seeds disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeRigidSheetFiniteDetection : MulAction Q V := filledOrbitGroupAction disc K

theorem finite_kernel_from_rigid_filled_sheets [Finite U] [Nonempty U]
    (embed : CellsEmbedded seeds K) {B : Graded V} (edges : B.edge=(H).Adj)
    (o : V) (root : ∀ v,B.level v=0 → v=o) (D : ChamberSheets B Q (Equiv.Perm U))
    (rigid : @RigidLiftedCubes Q V (V×U) _ (sheetSiteAction D.act D.identity D.product)
      Prod.fst (fun x y : V×U=>B.edge x.1 y.1 ∧ D.edge x.1 y.1 y.2=x.2)) :
    ∃ N : FiniteIndexNormalSubgroup Q, ∀ c : Finset (Orientation seeds),Good c →
      ∀ a∈(stabilizer c).map (QuotientGroup.mk' K),a∈N → a=1 := by
  let _ := vertexAction disc
  let _ := sheetSiteAction D.act D.identity D.product
  have moves (g : Q) {x y : V} (xy : B.edge x y) : B.edge (g • x) (g • y) := by
    have step : (H).Adj x y := edges ▸ xy
    have out : (H).Adj (g • x) (g • y) := filled_orbit_group_moves_adjacency disc K g step
    exact edges.symm ▸ out
  obtain ⟨σ,reads⟩ := sheet_representation B o root (fun g {_ _}=>moves g) D
  let N := FiniteIndexNormalSubgroup.ofSubgroup σ.ker
  let p := potential B D.edge
  let s : U := Classical.choice inferInstance
  let section_ (v : V) : V×U := (v,(p v)⁻¹ s)
  have readsEdge {v w : V} (vw : B.edge v w) : D.edge v w (section_ w).2=(section_ v).2 := by
    have word : D.edge v w*(p w)⁻¹=(p v)⁻¹ := by
      change D.edge v w*(potential B D.edge w)⁻¹=(potential B D.edge v)⁻¹
      rw [←integrate B D.edge D.closed vw]
      group
    exact congrArg (fun f : Equiv.Perm U=>f s) word
  have equivariant {a : Q} (inside : a∈N) (v : V) : a • section_ v=section_ (a • v) := by
    have killed : σ a=1 := inside
    have read : p (a • v)*D.act a v*(p v)⁻¹=1 := (reads a v).symm.trans killed
    have word : D.act a v*(p v)⁻¹=(p (a • v))⁻¹ := by
      exact mul_left_cancel (read.trans (mul_inv_cancel _).symm)
    exact Prod.ext rfl (congrArg (fun f : Equiv.Perm U=>f s) word)
  refine ⟨N,?_⟩
  intro c good a image inside
  obtain ⟨g,fixes,hit⟩ := image
  have aIs : (QuotientGroup.mk g : Q)=a := hit
  obtain ⟨I,hI,dec,chart,inj,next,range⟩ := filled_cell_boolean_vertices disc K loops embed c good
  let _ : Fintype I := hI
  let _ : DecidableEq I := dec
  let lift := section_ ∘ chart
  have subset (h : G) (keeps : h∈stabilizer c) :
      (QuotientGroup.mk h : Q) • Set.range chart⊆Set.range chart := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨x,inC,rfl⟩ := (range v).mp hv
    have read : c.image (translateChoice h)=c := preserves_iff.mp keeps
    have member : (h • x).val∈c := read ▸ Finset.mem_image_of_mem _ inC
    exact (range _).mpr ⟨h • x,member,(filled_orbit_group_moves_projected_vertex disc K h x).symm⟩
  have baseStable : a • Set.range chart=Set.range chart := by
    rw [←aIs]
    refine Set.Subset.antisymm (subset g fixes) (fun x insideChart=>?_ )
    have movesBack : (QuotientGroup.mk g⁻¹ : Q) • x∈Set.range chart :=
      subset g⁻¹ ((stabilizer c).inv_mem fixes) (Set.smul_mem_smul_set insideChart)
    have inv : (QuotientGroup.mk g⁻¹ : Q)=(QuotientGroup.mk g : Q)⁻¹ := map_inv (QuotientGroup.mk' K) g
    refine ⟨_,movesBack,?_⟩
    change (QuotientGroup.mk g : Q) • ((QuotientGroup.mk g⁻¹ : Q) • x)=x
    rw [inv,smul_inv_smul]
  have lifts (b : Q) (member : b∈N) (stable : b • Set.range chart=Set.range chart) :
      b • Set.range lift⊆Set.range lift := by
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    have there : b • chart v∈Set.range chart := stable ▸ Set.smul_mem_smul_set ⟨v,rfl⟩
    obtain ⟨w,found⟩ := there
    exact ⟨w,(congrArg section_ found).trans (equivariant member (chart v)).symm⟩
  have inverse : a⁻¹ • Set.range chart=Set.range chart :=
    (congrArg (a⁻¹ • ·) baseStable).symm.trans (inv_smul_smul a _)
  have liftStable : a • Set.range lift=Set.range lift := by
    refine Set.Subset.antisymm (lifts a inside baseStable) (fun x hx=>?_ )
    exact ⟨a⁻¹ • x,lifts a⁻¹ (N.toSubgroup.inv_mem inside) inverse (Set.smul_mem_smul_set hx),smul_inv_smul a x⟩
  exact rigid I lift inj (fun v j=>⟨edges.symm ▸ next v j,readsEdge (edges.symm ▸ next v j)⟩) a liftStable

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.finite_kernel_from_rigid_filled_sheets
