import WellNestedWordProblem.MalnormalSpecialQuotients.InducedWallSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteTreePortCharts
import WellNestedWordProblem.MalnormalSpecialQuotients.ProperSubdividedWallDual

/-! Apply the proper wallspace construction directly to native
wall and site models on the subdivision vertex orbits. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.CubicalGeometry.Depth SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V I : Type} [GroupLaw G] [MulAction G V]
variable {ev : T→G} {X : SimpleGraph V}
variable (tree : X.IsTree) (o : V) [Fact (WNPlane.TreeAction.Preserves G X)]
local notation "moves" => (Fact.out : WNPlane.TreeAction.Preserves G X)
local instance subdividedAction : MulAction G (Node tree o) := action tree o moves

variable {W P : Orbit G (Node tree o)→Type}
variable [∀ i : Orbit G (Node tree o),MulAction (MulAction.stabilizer G i.out) (W i)]
variable [∀ i : Orbit G (Node tree o),MulAction (MulAction.stabilizer G i.out) (P i)]
variable (side : ∀ i,W i→P i→Bool)

local notation "r" => (Quotient.out : Orbit G (Node tree o)→Node tree o)
local notation "wall" => (inducedFamilyVertex (G:=G) (Quotient.out : Orbit G (Node tree o)→Node tree o) W)
local notation "site" => (inducedFamilyVertex (G:=G) (Quotient.out : Orbit G (Node tree o)→Node tree o) P)
local notation "sign" => (inducedFamilySign (G:=G) (Quotient.out : Orbit G (Node tree o)→Node tree o) side)
local notation "Y" => (graph tree o)

local instance instMulActionInducedFamilyNodeQuotientOrbitRelOut_wNMSQTInducedSubdividedWallDual : MulAction G (InducedFamily (G:=G) r W) := inducedFamilyAction (G:=G) r W
local instance instMulActionInducedFamilyNodeQuotientOrbitRelOut_wNMSQTInducedSubdividedWallDual_1 : MulAction G (InducedFamily (G:=G) r P) := inducedFamilyAction (G:=G) r P

private theorem cast_fibre_value {U Z : Type} {f : U→Z} {a b : Z} (eq : a=b)
    (x : {u : U // f u=a}) : (eq ▸ x : {u : U // f u=b}).val=x.val := by
  cases eq
  rfl

set_option maxHeartbeats 1400000 in
theorem proper_dual_from_induced_subdivision_models [Finite (Orbit G (Node tree o))]
    (safe : WithoutInversions G X) (safe' : WithoutInversions G (Y))
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (e : X.Dart) (one : ∀ x y,X.Adj x y→Cross G e.fst e.snd x y)
    (Q : ℕ) (edgeQC : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G))
    (natural : ∀ i (h : MulAction.stabilizer G i.out) w x,side i (h • w) (h • x)=side i w x)
    (orbitBank : ∀ i,HasOrbitBank (⊤ : Subgroup (MulAction.stabilizer G i.out)) (Set.univ : Set (W i)))
    (qc : ∀ i (w : W i),∃ R,SetConvex (wordDistance m)
      (((MulAction.stabilizer (MulAction.stabilizer G i.out) w).map (MulAction.stabilizer G i.out).subtype : Subgroup G) : Set G) R)
    (inhabited : ∀ i,Nonempty (P i))
    (localFinite : ∀ i (x y : P i),(physicalSeparators (side i) x y).Finite)
    (localProper : ∀ i (x : P i) R,
      {h : MulAction.stabilizer G i.out | (physicalSeparators (side i) x (h • x)).ncard≤R}.Finite)
    (A : I→(Y).Dart)
    (ports : ∀ i,EdgePortDatum (G:=G) wall site sign (A i).fst (A i).snd)
    (distinct : ∀ i j v w,Cross G (A i).fst (A i).snd v w→Cross G (A j).fst (A j).snd v w→i=j)
    (full : ∀ {x y},(Y).Adj x y→∃ i,Cross G (A i).fst (A i).snd x y)
    (base : Node tree o) :
    ∃ s : List (Set G),∃ _ : Discrete s,
      Nonempty (LocalFamily s) ∧ (∀ c : Finset (Orientation s),Good c → Finite (stabilizer c)) ∧
        ∀ d : (Y).Dart,transverseTrace (fun g : G=>g • base) d∈orbits s := by
  let _ := action tree o moves
  let moveWall := induced_family_vertex_moves (G:=G) r W
  let moveSite := induced_family_vertex_moves (G:=G) r P
  let moveSign := induced_family_sign_moves r side natural
  let F := allOrbitWallMatches wall site sign A ports moveWall (preserves tree o moves) safe' distinct
  let S := allOrbitWallSideCharts wall site sign A ports moveWall moveSite moveSign (preserves tree o moves) safe' distinct full
  let B := equivariantOrbitWallCharts wall site sign A ports moveWall moveSite moveSign (preserves tree o moves) safe' distinct full
  let _ := assembledWallGermAction F S B
  let QW := InducedFamily (G:=G) r W
  let leaf (w : QW) : Σ v : Node tree o,{z : QW // wall z=v} := ⟨wall w,w,rfl⟩
  have liftMoves (g : G) (w : QW) : leaf (g • w)=g • leaf w :=
    sigma_fiber_point_injective wall rfl
  have onto : Function.Surjective leaf := by
    rintro ⟨v,⟨w,rfl⟩⟩
    exact ⟨w,rfl⟩
  have germBank : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Σ v : Node tree o,{z : QW // wall z=v})) := by
    have read := equivariant_image_orbit_bank (induced_family_has_orbit_bank W orbitBank) leaf liftMoves
    simpa only [Set.image_univ,Set.range_eq_univ.mpr onto] using read
  have ambientQC (w : QW) : ∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G w : Set G) R := by
    obtain ⟨i,g,h,rfl⟩ := induced_family_move_from_representative W w
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj,induced_family_base_stabilizer W i h]
    obtain ⟨R,hR⟩ := qc i h
    exact conjugate_convex m C hyp _ g hR
  have localQC (w : Σ v : Node tree o,{z : QW // wall z=v}) :
      ∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G w : Set G) R := by
    obtain ⟨w,rfl⟩ := onto w
    have eq : MulAction.stabilizer G (leaf w)=MulAction.stabilizer G w := by
      ext h
      exact ⟨fun fix=>congrArg (fun z : Σ v : Node tree o,{w : QW // wall w=v}=>z.2.val) fix,
        fun fix=>(liftMoves h w).symm.trans (congrArg leaf fix)⟩
    rw [eq]
    exact ambientQC w
  let atBase := Classical.choice (induced_families_inhabited P inhabited base)
  apply proper_dual_of_subdivided_wall_charts tree o moves F S B safe ⟨base,atBase⟩ m C hyp
    (fun _ _=>rfl) e one Q edgeQC almost germBank localQC
    (induced_families_inhabited P inhabited)
  · intro v x y
    exact induced_wall_separators_finite side natural localFinite v x.val y.val x.property y.property
  · intro x R
    apply (induced_wall_orbit_proper side natural localProper x.2.val R).subset
    rintro g ⟨fixed,bounded⟩
    have here : g • x.1=x.1 := fixed
    have atX : site (g • x.2.val)=site x.2.val :=
      (moveSite g x.2.val).trans ((congrArg (g • ·) x.2.property).trans (here.trans x.2.property.symm))
    refine ⟨atX,?_⟩
    change (inducedSeparators side (site x.2.val) x.2.val (g • x.2.val)).ncard≤R
    rw [x.2.property]
    have same : (fixed ▸ (B.chart g).siteMap x.1 x.2 : {u // site u=x.1}).val=g • x.2.val :=
      cast_fibre_value fixed ((B.chart g).siteMap x.1 x.2)
    change {w : {z // wall z=x.1} | sign w.val x.2.val≠
      sign w.val (fixed ▸ (B.chart g).siteMap x.1 x.2 : {u // site u=x.1}).val}.ncard≤R at bounded
    rw [same] at bounded
    exact bounded

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.proper_dual_from_induced_subdivision_models
