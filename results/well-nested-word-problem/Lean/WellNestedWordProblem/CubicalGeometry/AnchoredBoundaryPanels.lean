import WellNestedWordProblem.CubicalGeometry.ReferenceBoundaryFibers
import WellNestedWordProblem.CubicalGeometry.FilledBoundaryGroupIntersections

/-! A reference token on the appropriate bank recovers a unique
actual panel in each boundary component above that reference. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 1500000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)

theorem filled_panel_reference_contains_germ {B : Graded V} {k : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (p : FilledColorPanel disc K loops P label paint j) :
    CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) p.val.1 (paint p.val.2)∈
        filledPanelReference disc K loops P label N k paint j p ∧
    CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) (Rev p.val.1) (paint p.val.2)∈
        filledPanelReference disc K loops P label N k paint j p := by
  let b := colorBoundaryOfPanel disc K loops P label paint j p
  have site : Src p.val.1∈filledColorBoundarySupport disc K loops P label paint j b := by
    constructor
    · exact ⟨p.val.2,ReflTransGen.refl,p.property.1.symm⟩
    · change Src p.val.1∈filledOrientedWallBank disc K loops (Oriented p.val.1)
      rw [filled_oriented_bank_of_germ]
      exact ⟨p.val.1,rfl,rfl⟩
  exact ⟨⟨p.val.1,site,rfl,Or.inl rfl⟩,⟨p.val.1,site,rfl,Or.inr rfl⟩⟩

theorem filled_boundary_chamber_site_unique {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) {n : ℕ} (paint : (V×U)→Z→Fin n) (j : Fin n)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) (edges : B.edge=(H).Adj)
    (b : FilledColorBoundary disc K loops P label paint j) {x y : V×U}
    (insideX : x∈b.val.1) (insideY : y∈b.val.1) (same : x.1=y.1) : x=y := by
  obtain ⟨p,hp⟩ := b.property
  have ch : reachedSites P.liftedEdge p.val.2=b.val.1 := congrArg Prod.fst hp
  have ax : ReflTransGen P.liftedEdge p.val.2 x := by
    change x∈reachedSites P.liftedEdge p.val.2
    rwa [ch]
  have ay : ReflTransGen P.liftedEdge p.val.2 y := by
    change y∈reachedSites P.liftedEdge p.val.2
    rwa [ch]
  have center (v : V) : ∃ B' : Graded V,B'.edge=B.edge ∧ B'.level v=0 :=
    ⟨filledGrading disc K geometry embed loops v,edges.symm,filled_depth_at_root disc K geometry embed loops v⟩
  let C := {z : V×U // ReflTransGen P.liftedEdge p.val.2 z}
  have eq : (⟨x,ax⟩ : C)=⟨y,ay⟩ := P.developed_component_projection_injective center p.val.2 same
  exact congrArg (fun z : C=>z.val) eq

theorem filled_boundary_has_anchored_panel {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) (edges : B.edge=(H).Adj)
    (r : ℕ) (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → label b∈N (label a))
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (b : FilledColorBoundary disc K loops P label paint j) (e : E) (c : Z→Fin (k+1))
    (given : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) e c∈
      filledBoundaryReference disc K loops P label N k paint j b)
    (side : b.val.2=Oriented e) :
    ∃ q : FilledColorPanel disc K loops P label paint j,
      q.val.1=e ∧ colorBoundaryOfPanel disc K loops P label paint j q=b ∧
      Same N (k+1) c (paint q.val.2) (label (Wall e)) := by
  let key := colorBoundaryOfPanel disc K loops P label paint j
  obtain ⟨bit,s,orient,place⟩ :=
    filled_reference_germ_has_anchor disc K loops P label N k paint j b e c given
  have bitFalse : bit=false := by
    cases bit with
    | false => rfl
    | true =>
      change b.val.2=Oriented (Rev e) at orient
      have eq : Oriented (Rev e)=Oriented e := orient.symm.trans side
      rw [←filled_wall_complement_of_germ] at eq
      exact (filled_wall_complement_ne disc K loops (Oriented e) eq).elim
  have atSite : (Src e,s)∈b.val.1 := by
    simpa only [bitFalse,Bool.false_eq_true,ite_false] using place
  let p := b.property.choose
  have keyP : key p=b := Subtype.ext b.property.choose_spec
  have pOrient : Oriented p.val.1=Oriented e :=
    (congrArg (fun a=>a.val.2) keyP).trans side
  have pSide : Side p.val.1=Side e := congrArg Subtype.val pOrient
  have support : Src e∈filledColorBoundarySupport disc K loops P label paint j (key p) := by
    have inCh : (Src e,s)∈(key p).val.1 := keyP.symm ▸ atSite
    constructor
    · exact ⟨(Src e,s),inCh,rfl⟩
    · change Src e∈filledOrientedWallBank disc K loops (Oriented p.val.1)
      rw [filled_oriented_bank_of_germ]
      exact ⟨e,rfl,pSide.symm⟩
  rw [filled_color_boundary_support_eq disc K loops P label paint j geometry embed edges p] at support
  obtain ⟨t,reached,missing⟩ := support
  have back : filledBankCrossingMissing disc K loops P e (Src e,t) := by
    obtain ⟨g,source,onSide,no⟩ := missing
    have atSide : Side g=Side e := onSide.trans pSide
    have ends := filled_crossing_target_unique disc K loops source atSide
    exact ⟨e,rfl,rfl,by simpa only [ends] using no⟩
  have remove : ∀ u : U,¬P.edge (Src e) (Dst e) t u := by
    obtain ⟨g,source,onSide,no⟩ := back
    rwa [filled_crossing_target_unique disc K loops source onSide] at no
  have old := filled_color_panel_missing disc K loops P label paint j p
  have stamp := filled_boundary_label_type_preserved disc K loops geometry embed P edges r k label N near
    paint j (fun {_ _}=>higher) (fun {_ _}=>matched) reached old missing p.property.2.2
  have full := (CubicalGeometry.WallColoring.same_stabilizes_at_color_rank N k (paint p.val.2) (paint (Src e,t))
    (label (Wall p.val.1)) (by rw [p.property.2.2]; exact Nat.le_of_lt_succ j.isLt)).mp stamp
  have eqWall : Wall p.val.1=Wall e := Quotient.sound (Or.inl pOrient)
  have colour : paint (Src e,t) (label (Wall e))=j := by
    rw [←eqWall,←full.color N]
    exact p.property.2.2
  let q : FilledColorPanel disc K loops P label paint j := ⟨(e,(Src e,t)),rfl,remove,colour⟩
  have component : key q=key p :=
    Subtype.ext (Prod.ext
      (reached_sites_eq_of_reach P.liftedEdge (fun {_ _}=>P.lifted_edge_symm) reached).symm pOrient.symm)
  refine ⟨q,rfl,component.trans keyP,?_⟩
  exact (same_iff N (k+1) (label (Wall e)) _ _).mp
    (((same_iff N (k+1) (label (Wall e)) _ _).mpr
      (filled_reference_germ_has_type disc K loops P label N k paint j b e c given)).trans
    ((same_iff N (k+1) (label (Wall e)) _ _).mpr (eqWall ▸ full)))

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_panel_reference_contains_germ
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_boundary_has_anchored_panel
