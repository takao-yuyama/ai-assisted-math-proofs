import WellNestedWordProblem.CubicalGeometry.FilledBoundaryComponents
import WellNestedWordProblem.CubicalGeometry.PartialBoundaryHalfspaces

/-! In a chamber, two distinct current-colour boundary components
have finite common stabilizer. The chamber lies in the incident
halfspace, which distinguishes an oriented wall from its opposite. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry.TriangleCore Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "O" => (FilledOrientedWall disc K loops)
local notation "W" => (FilledWall disc K loops)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Bank" => (filledOrientedWallBank disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledBoundaryGroupIntersections : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeFilledBoundaryGroupIntersections : MulAction Q O := filledOrientedWallAction disc K loops

theorem filled_color_boundary_fix_preserves_support {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint) :
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := filledColorBoundaryAction disc K loops P label paint j D
    ∀ (b : FilledColorBoundary disc K loops P label paint j) (g : Q),g • b=b → g • filledColorBoundarySupport disc K loops P label paint j b=filledColorBoundarySupport disc K loops P label paint j b := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  intro b g fixed
  have carries (a : Q) (eq : a • b=b) : a • filledColorBoundarySupport disc K loops P label paint j b⊆filledColorBoundarySupport disc K loops P label paint j b := by
    have pair : a • b.val=b.val := congrArg Subtype.val eq
    have chamber : a • b.val.1=b.val.1 := congrArg Prod.fst pair
    have wall : a • b.val.2=b.val.2 := congrArg Prod.snd pair
    have bank : a • Bank b.val.2=Bank b.val.2 := by rw [←filled_wall_bank_moves,wall]
    rintro _ ⟨_,⟨⟨x,atX,rfl⟩,inBank⟩,rfl⟩
    refine ⟨⟨a • x,chamber ▸ Set.smul_mem_smul_set atX,rfl⟩,bank ▸ Set.smul_mem_smul_set inBank⟩
  have back : g⁻¹ • b=b := (congrArg (g⁻¹ • ·) fixed).symm.trans (inv_smul_smul g b)
  exact Set.Subset.antisymm (carries g fixed) (fun x hx=>
    ⟨g⁻¹ • x,carries g⁻¹ back (Set.smul_mem_smul_set hx),smul_inv_smul g x⟩)

omit [K.Normal] in
theorem filled_color_boundary_support_eq {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (edges : B.edge=(H).Adj) (p : FilledColorPanel disc K loops P label paint j) :
    filledColorBoundarySupport disc K loops P label paint j (colorBoundaryOfPanel disc K loops P label paint j p) =
      {x : V | ∃ s : U,ReflTransGen P.liftedEdge p.val.2 (x,s) ∧
        filledBankCrossingMissing disc K loops P p.val.1 (x,s)} := by
  have develop := filled_boundary_bank_eq disc K loops P geometry embed edges p.val.1 p.val.2
    (filled_color_panel_missing disc K loops P label paint j p)
  rw [develop]
  change Prod.fst '' reachedSites P.liftedEdge p.val.2 ∩ Bank (Oriented p.val.1)=_
  rw [filled_oriented_bank_of_germ]
  apply congrArg (fun s : Set V=>s∩filledWallBank disc K loops p.val.1)
  ext x
  constructor
  · rintro ⟨⟨z,s⟩,path,rfl⟩
    exact ⟨s,path⟩
  · rintro ⟨s,path⟩
    exact ⟨(x,s),path,rfl⟩

theorem filled_color_distinct_component_groups_finite {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds),Good c →
      Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (δ k : ℕ) (hyperbolic : Rips.FourPoint (filledMetric disc K loops) δ)
    (N : Z→Finset Z) (near : ∀ a b,(filledWallProximity disc K loops (4*δ)).Adj a b → label b∈N (label a))
    (proper : ∀ x a b,b∈N a → paint x a≠paint x b)
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → j < paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (b c : FilledColorBoundary disc K loops P label paint j) (chamber : b.val.1=c.val.1) (different : b≠c) :
    letI := filledColorBoundaryAction disc K loops P label paint j D
    Finite (MulAction.stabilizer Q b⊓MulAction.stabilizer Q c : Subgroup Q) := by
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  obtain ⟨p,hp⟩ := b.property
  obtain ⟨q,hq⟩ := c.property
  obtain rfl : colorBoundaryOfPanel disc K loops P label paint j p=b := Subtype.ext hp
  obtain rfl : colorBoundaryOfPanel disc K loops P label paint j q=c := Subtype.ext hq
  have first := filled_color_panel_missing disc K loops P label paint j p
  have second := filled_color_panel_missing disc K loops P label paint j q
  have stated : q.val.2∈(colorBoundaryOfPanel disc K loops P label paint j q).val.1 := ReflTransGen.refl
  have found : q.val.2∈(colorBoundaryOfPanel disc K loops P label paint j p).val.1 := chamber.symm ▸ stated
  have reached : ReflTransGen P.liftedEdge p.val.2 q.val.2 := found
  have wallDiff : Wall p.val.1≠Wall q.val.1 := by
    intro same
    have relates : Oriented p.val.1=Oriented q.val.1 ∨
        Oriented p.val.1=filledWallComplement disc K loops (Oriented q.val.1) := Quotient.exact same
    rcases relates with holds|opposed
    · exact different (Subtype.ext (Prod.ext chamber holds))
    · have atP := partial_chamber_lies_on_boundary_side disc K loops geometry embed P D.edgeGraph first reached
      have atQ := partial_chamber_lies_on_boundary_side disc K loops geometry embed P D.edgeGraph second ReflTransGen.refl
      have val : (Oriented p.val.1).val=(Oriented q.val.1).valᶜ := congrArg Subtype.val opposed
      have on : q.val.2.1∈(Oriented q.val.1).valᶜ := val ▸ atP
      exact on atQ
  have finite := filled_colored_boundary_joint_stabilizer_finite disc K loops geometry embed P
    D.edgeGraph L images δ k hyperbolic label N near paint j proper (fun {_ _}=>higher)
    (fun {_ _}=>matched) reached first second wallDiff p.property.2.2 q.property.2.2
  let F := MulAction.stabilizer Q (filledColorBoundarySupport disc K loops P label paint j (colorBoundaryOfPanel disc K loops P label paint j p))⊓MulAction.stabilizer Q (filledColorBoundarySupport disc K loops P label paint j (colorBoundaryOfPanel disc K loops P label paint j q))
  have _ : Finite F := by
    dsimp only [F]
    rw [filled_color_boundary_support_eq disc K loops P label paint j geometry embed D.edgeGraph p,
      filled_color_boundary_support_eq disc K loops P label paint j geometry embed D.edgeGraph q]
    exact finite
  apply Finite.of_injective (fun g : (MulAction.stabilizer Q (colorBoundaryOfPanel disc K loops P label paint j p)⊓MulAction.stabilizer Q (colorBoundaryOfPanel disc K loops P label paint j q) : Subgroup Q)=>
    (⟨g.val,filled_color_boundary_fix_preserves_support disc K loops P label paint j D _ _ g.property.1,
      filled_color_boundary_fix_preserves_support disc K loops P label paint j D _ _ g.property.2⟩ : F))
  intro x y eq
  exact Subtype.ext (congrArg (fun z : F=>z.val) eq)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_color_distinct_component_groups_finite
