import WellNestedWordProblem.CubicalGeometry.BalancedBoundaryReferences
import WellNestedWordProblem.CubicalGeometry.ChamberCoverDynamics
import WellNestedWordProblem.CubicalGeometry.RegularRefinementStabilizers

/-! A regular extra factor is constant along old lifted edges.
It preserves the descending types, balances, and cube rigidity. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2100000
noncomputable section

variable {G U R Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Wall" => (filledWallOfGerm disc K loops)

def oldFilledSite (x : V×(U×R)) : V×U := (x.1,x.2.1)

def filledFactorPaint {n : ℕ} (paint : (V×U)→Z→Fin n) (x : V×(U×R)) : Z→Fin n :=
  paint (oldFilledSite disc K x)

theorem filled_factor_lifted_reach {B : Graded V} (P : PartialChamberSheets B U)
    (x y : V×(U×R)) :
    ReflTransGen (P.withConstantFactor R).liftedEdge x y ↔
      ReflTransGen P.liftedEdge (oldFilledSite disc K x) (oldFilledSite disc K y) ∧ x.2.2=y.2.2 := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨.refl,rfl⟩
    | tail _ edge ih => exact ⟨ih.1.tail ⟨edge.1,edge.2.1⟩,ih.2.trans edge.2.2⟩
  · rintro ⟨old,factor⟩
    have lift (a b : V×U) (s : R) (p : ReflTransGen P.liftedEdge a b) :
        ReflTransGen (P.withConstantFactor R).liftedEdge (a.1,(a.2,s)) (b.1,(b.2,s)) := by
      induction p with
      | refl => exact .refl
      | tail _ edge ih => exact ih.tail ⟨edge.1,edge.2,rfl⟩
    have lifted := lift (oldFilledSite disc K x) (oldFilledSite disc K y) x.2.2 old
    have read : (y.1,(y.2.1,x.2.2))=y := Prod.ext rfl (Prod.ext rfl factor)
    simpa only [oldFilledSite,Prod.mk.eta,read] using lifted

def filledFactorCut {B : Graded V} {k : ℕ} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (S : FilledColorCut disc K loops P label N k paint j) :
    FilledColorCut disc K loops (P.withConstantFactor R) label N k
      (filledFactorPaint disc K (R:=R) paint) j where
  geometry := S.geometry
  embed := S.embed
  edges := S.edges
  radius := S.radius
  near := S.near
  proper x := S.proper (oldFilledSite disc K x)
  higher {x y} edge := S.higher
    (show P.liftedEdge (oldFilledSite disc K x) (oldFilledSite disc K y) from ⟨edge.1,edge.2.1⟩)
  matched {x y} edge := S.matched
    (show P.liftedEdge (oldFilledSite disc K x) (oldFilledSite disc K y) from ⟨edge.1,edge.2.1⟩)
  totalHigher x e atX higher := by
    obtain ⟨t,edge⟩ := S.totalHigher (oldFilledSite disc K x) e atX higher
    exact ⟨(t,x.2.2),edge.1,edge.2,rfl⟩

theorem filled_factor_face_counts {n : ℕ} (label : W→Z) (N : Z→Finset Z) (d : ℕ)
    (paint : (V×U)→Z→Fin n) (balance : FilledFaceCounts disc K loops label N d n paint) :
    FilledFaceCounts disc K loops label N d n (filledFactorPaint disc K (R:=R) paint) := by
  intro e t
  let z := label (Wall e)
  let F (v : V) := {s : U // wallType N d z (paint (v,s))=t}
  let split (v : V) : {s : U×R // wallType N d z (filledFactorPaint disc K paint (v,s))=t} ≃ F v×R :=
    { toFun := fun s=>(⟨s.val.1,s.property⟩,s.val.2)
      invFun := fun s=>⟨(s.1.val,s.2),s.1.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (Nat.card_congr (split (Src e))).trans ((Nat.card_prod ..).trans
    ((congrArg (· * Nat.card R) (balance e t)).trans
      ((Nat.card_prod ..).symm.trans (Nat.card_congr (split (Dst e))).symm)))

variable [K.Normal]
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledRegularFactors : MulAction Quo V := filledOrbitGroupAction disc K

structure FilledChamberFactor {B : Graded V} {n : ℕ} (P : PartialChamberSheets B U)
    (label : W→Z) (paint : (V×U)→Z→Fin n) (D : FilledPanelDynamics disc K loops P label paint)
    (R : Type) where
  lift : Quo→(V×U)→Equiv.Perm R
  one : ∀ x,lift 1 x=1
  mul : ∀ (g h : Quo) (x : V×U),lift (g*h) x=lift g (h • x.1,D.perm h x.1 x.2)*lift h x
  constant : ∀ (g : Quo) {x y : V×U},P.liftedEdge x y → lift g x=lift g y

def filledFactorDynamics {B : Graded V} {n : ℕ} (P : PartialChamberSheets B U)
    (label : W→Z) (paint : (V×U)→Z→Fin n) (D : FilledPanelDynamics disc K loops P label paint)
    (F : FilledChamberFactor disc K loops P label paint D R) :
    FilledPanelDynamics disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) where
  perm g v := CubicalGeometry.SquarePaths.fiberPermutation (D.perm g v) (fun s=>F.lift g (v,s))
  one v := by
    apply Equiv.ext
    intro x
    change (D.perm 1 v x.1,F.lift 1 (v,x.1) x.2)=x
    rw [D.one,F.one]
    rfl
  mul g h v := by
    apply Equiv.ext
    intro x
    change (D.perm (g*h) v x.1,F.lift (g*h) (v,x.1) x.2)=
      (D.perm g (h • v) (D.perm h v x.1),F.lift g (h • v,D.perm h v x.1) (F.lift h (v,x.1) x.2))
    rw [D.mul,F.mul]
    rfl
  edgeGraph := D.edgeGraph
  preserves g {x y} h := by
    have edge : P.liftedEdge (oldFilledSite disc K x) (oldFilledSite disc K y) := ⟨h.1,h.2.1⟩
    have natural := D.preserves g edge
    refine ⟨natural.1,natural.2,?_⟩
    change F.lift g (oldFilledSite disc K x) x.2.2=F.lift g (oldFilledSite disc K y) y.2.2
    rw [F.constant g edge,h.2.2]
  color g x := D.color g (oldFilledSite disc K x)

theorem filled_factor_cube_rigid {B : Graded V} {n : ℕ} (P : PartialChamberSheets B U)
    (label : W→Z) (paint : (V×U)→Z→Fin n) (D : FilledPanelDynamics disc K loops P label paint)
    (F : FilledChamberFactor disc K loops P label paint D R) :
    letI := filledPanelSiteAction disc K loops P label paint D
    RigidLiftedCubes (Q:=Quo) Prod.fst P.liftedEdge →
    letI := filledPanelSiteAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint)
      (filledFactorDynamics disc K loops P label paint D F)
    RigidLiftedCubes (Q:=Quo) Prod.fst (P.withConstantFactor R).liftedEdge := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  intro rigid
  let _ := filledPanelSiteAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint)
    (filledFactorDynamics disc K loops P label paint D F)
  exact rigid_lifted_cubes_pullback (Q:=Quo) Prod.fst (oldFilledSite disc K) (fun _ _=>rfl) rigid
    (fun {_ _} h=>⟨h.1,h.2.1⟩)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_factor_lifted_reach
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_factor_cube_rigid
