import WellNestedWordProblem.AnnulusSplitting.CutTotalLength
import WellNestedWordProblem.AnnulusSplitting.CyclicPowerCover
import WNGeometrySchreierPowerDegree
import WNNormalPatternMarkedDescent

/-! The lift of a finite cut to a positive-power cover has the expected
degree over its crossed edges and over the triangles incident to them. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPowerCoverComplexity {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) (n : ℕ) {S : Set (V × Geometry.Schreier.Vertex a)}

abbrev powerCutSide (S : Set (V × Geometry.Schreier.Vertex a)) : Set (V × Geometry.Schreier.Vertex (a^n)) :=
  powerGraphToCoset v a n ⁻¹' S

theorem finiteCut_power (cut : FiniteCut (liftedGraph v a) S) (positive : 0 < n) :
    FiniteCut (liftedGraph v (a^n)) (powerCutSide v a n S) :=
  cut.pullback_of_finite_fibers (powerGraphToCoset v a n) (powerGraphToCoset_surjective v a n)
    (fun _ small => finite_preimage_powerGraphToCoset v a positive small)
    (fun e => Or.inr ((powerGraphToCoset v a n).map_adj e))

def powerCutEdgeProjection (e : CutEdge v (a^n) (powerCutSide v a n S)) : CutEdge v a S :=
  ⟨(powerGraphToCoset v a n e.val.1,powerGraphToCoset v a n e.val.2),
    (powerGraphToCoset v a n).map_adj e.property.1,e.property.2⟩

theorem powerLift_unique {x y z : V × Geometry.Schreier.Vertex (a^n)}
    (xy : (liftedGraph v (a^n)).Adj x y) (xz : (liftedGraph v (a^n)).Adj x z)
    (equal : powerGraphToCoset v a n y = powerGraphToCoset v a n z) : y = z := by
  have first : y.1 = z.1 := congrArg (fun p : V × Geometry.Schreier.Vertex a => p.1) equal
  have next := xy.2
  rw [first] at next
  exact Prod.ext first (next.symm.trans xz.2)

private theorem sigma_fibre_ext {X Y Z : Type*} {f : X → Z} {g : Y → Z}
    {p q : Σ y : Y, {x : X // f x = g y}}
    (first : p.1 = q.1) (second : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨y,x⟩
  rcases q with ⟨z,w⟩
  change y = z at first
  subst z
  exact congrArg (Sigma.mk y) (Subtype.ext second)

/-- A lifted crossing edge is specified by its projected edge and the
choice of a sheet at the inside endpoint. -/
def powerCutEdgeEquiv : CutEdge v (a^n) (powerCutSide v a n S) ≃
    Σ e : CutEdge v a S, {x : V × Geometry.Schreier.Vertex (a^n) // powerGraphToCoset v a n x = e.val.1} := by
  let encode (e : CutEdge v (a^n) (powerCutSide v a n S)) :
      Σ d : CutEdge v a S, {x : V × Geometry.Schreier.Vertex (a^n) // powerGraphToCoset v a n x = d.val.1} :=
    ⟨powerCutEdgeProjection v a n e,⟨e.val.1,rfl⟩⟩
  refine Equiv.ofBijective encode ⟨?_,?_⟩
  · intro e d eq
    have left : e.val.1 = d.val.1 := congrArg
      (fun z : Σ d : CutEdge v a S, {x : V × Geometry.Schreier.Vertex (a^n) // powerGraphToCoset v a n x = d.val.1} =>
        z.2.val) eq
    have project_right : powerGraphToCoset v a n e.val.2 = powerGraphToCoset v a n d.val.2 :=
      congrArg (fun z => z.1.val.2) eq
    have adj : (liftedGraph v (a^n)).Adj e.val.1 d.val.2 := left.symm ▸ d.property.1
    exact Subtype.ext (Prod.ext left (powerLift_unique v a n e.property.1 adj project_right))
  · rintro ⟨e,x,hx⟩
    have downstairs : (liftedGraph v a).Adj (powerGraphToCoset v a n x) e.val.2 := hx.symm ▸ e.property.1
    obtain ⟨z,edge,hz⟩ := powerGraphToCoset_lift v a n downstairs
    have inS : powerGraphToCoset v a n x ∈ S := hx.symm ▸ e.property.2.1
    have outS : powerGraphToCoset v a n z ∉ S := hz.symm ▸ e.property.2.2
    let d : CutEdge v (a^n) (powerCutSide v a n S) := ⟨(x,z),edge,inS,outS⟩
    exact ⟨d,sigma_fibre_ext (Subtype.ext (Prod.ext hx hz)) rfl⟩

private def graphFibreSheetEquiv (y : V × Geometry.Schreier.Vertex a) :
    {x : V × Geometry.Schreier.Vertex (a^n) // powerGraphToCoset v a n x = y} ≃
      {s : Geometry.Schreier.Vertex (a^n) // Geometry.Schreier.quotientOfPower a (a^n) n rfl s = y.2} where
  toFun x := ⟨x.val.2,congrArg Prod.snd x.property⟩
  invFun s := ⟨(y.1,s.val),Prod.ext rfl s.property⟩
  left_inv x := Subtype.ext (Prod.ext (congrArg Prod.fst x.property).symm rfl)
  right_inv _ := rfl

/-- Edge weight multiplies by the degree of a positive-power lift. -/
theorem weight_power_cut (cut : FiniteCut (liftedGraph v a) S) (positive : 0 < n)
    (infinite : Function.Injective (fun j : ℤ => a^j)) :
    (crossingEdges (liftedGraph v (a^n)) (powerCutSide v a n S)).ncard =
      n * (crossingEdges (liftedGraph v a) S).ncard := by
  classical
  let _ := cut.finite_crossingEdges.fintype
  let _ (e : CutEdge v a S) : Finite {x : V × Geometry.Schreier.Vertex (a^n) // powerGraphToCoset v a n x = e.val.1} :=
    (finite_fiber_powerGraphToCoset v a positive e.val.1).to_subtype
  change Nat.card (CutEdge v (a^n) (powerCutSide v a n S)) = n * Nat.card (CutEdge v a S)
  rw [Nat.card_congr (powerCutEdgeEquiv v a n),Nat.card_sigma]
  have fibre (e : CutEdge v a S) :
      Nat.card {x : V × Geometry.Schreier.Vertex (a^n) // powerGraphToCoset v a n x = e.val.1} = n :=
    (Nat.card_congr (graphFibreSheetEquiv v a n e.val.1)).trans
      (Geometry.Schreier.natCard_powerFiber positive infinite e.val.1.2)
  simp [fibre,Nat.card_eq_fintype_card,mul_comm]

/-- Project a lifted simplex by forgetting the finer sheet. -/
abbrev powerCellProjection {k : ℕ} : CoverCell v (a^n) k → CoverCell v a k :=
  LiftedCell.mapSheet (powerCosetToCoset a n) (powerCosetToCoset_equivariant a n)

private theorem sheet_congr {k : ℕ} {X : Type*} [MulAction Gᵐᵒᵖ X]
    {e f : LiftedCell v X k} (eq : e = f) {i : V} (hi : i ∈ e.base.val) (hi' : i ∈ f.base.val) :
    e.sheet ⟨i,hi⟩ = f.sheet ⟨i,hi'⟩ := by
  subst f
  rfl

/-- The fibre over a nonempty lifted cell is the fibre of any of its
vertex sheets. -/
def powerCellFiberEquiv {k : ℕ} (f : CoverCell v a k) (i : f.base.val) :
    {s : Geometry.Schreier.Vertex (a^n) // Geometry.Schreier.quotientOfPower a (a^n) n rfl s = f.sheet i} ≃
      {c : CoverCell v (a^n) k // powerCellProjection v a n c = f} := by
  let lift (s : {s : Geometry.Schreier.Vertex (a^n) // Geometry.Schreier.quotientOfPower a (a^n) n rfl s = f.sheet i}) :
      {c : CoverCell v (a^n) k // powerCellProjection v a n c = f} := by
    let c := LiftedCell.atSheet v f.base i s.val
    refine ⟨c,LiftedCell.eq_of_base_and_sheet rfl i.property i.property ?_⟩
    change powerCosetToCoset a n (c.sheet i) = f.sheet i
    rw [show c.sheet i = s.val from LiftedCell.atSheet_root v f.base i s.val]
    exact s.property
  refine Equiv.ofBijective lift ⟨?_,?_⟩
  · intro s t eq
    apply Subtype.ext
    have sheet := sheet_congr v (congrArg Subtype.val eq) i.property i.property
    change (LiftedCell.atSheet v f.base i s.val).sheet i =
      (LiftedCell.atSheet v f.base i t.val).sheet i at sheet
    simpa only [LiftedCell.atSheet_root] using sheet
  · intro c
    have base : c.val.base = f.base := congrArg LiftedCell.base c.property
    have hi : i.val ∈ c.val.base.val := by rw [base]; exact i.property
    let j : c.val.base.val := ⟨i.val,hi⟩
    have projects : Geometry.Schreier.quotientOfPower a (a^n) n rfl (c.val.sheet j) = f.sheet i :=
      sheet_congr v c.property hi i.property
    refine ⟨⟨c.val.sheet j,projects⟩,Subtype.ext ?_⟩
    change LiftedCell.atSheet v f.base i (c.val.sheet j) = c.val
    exact LiftedCell.eq_of_base_and_sheet base.symm i.property hi
      (LiftedCell.atSheet_root v f.base i (c.val.sheet j))

theorem natCard_powerCellFiber {k : ℕ} (hk : 0 < k) (f : CoverCell v a k) (positive : 0 < n)
    (infinite : Function.Injective (fun j : ℤ => a^j)) :
    Nat.card {c : CoverCell v (a^n) k // powerCellProjection v a n c = f} = n := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (f.base.property.2.symm ▸ hk)
  exact (Nat.card_congr (powerCellFiberEquiv v a n f ⟨i,hi⟩)).symm.trans
    (Geometry.Schreier.natCard_powerFiber positive infinite (f.sheet ⟨i,hi⟩))

private theorem face_crossed_iff {b : G} {U : Set (V × Geometry.Schreier.Vertex b)} (f : CoverCell v b 3) :
    (∃ e : CutEdge v b U, (cutEdgeCell v b U e).Incidence f) ↔
      ∃ i j : f.base.val, liftedCellVertex v b f i ∈ U ∧ liftedCellVertex v b f j ∉ U := by
  constructor
  · rintro ⟨e,inc⟩
    obtain ⟨i,j,first,last⟩ := (cutEdgeCell_incident_iff v b U).mp inc
    exact ⟨i,j,first.symm ▸ e.property.2.1,last.symm ▸ e.property.2.2⟩
  · rintro ⟨i,j,hi,hj⟩
    exact ⟨faceCrossingEdge v b U hi hj,faceCrossingEdge_incident v b U hi hj⟩

private theorem powerFace_crossed_iff (f : CoverCell v (a^n) 3) :
    (∃ e : CutEdge v (a^n) (powerCutSide v a n S),
      (cutEdgeCell v (a^n) (powerCutSide v a n S) e).Incidence f) ↔
      ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence (powerCellProjection v a n f) := by
  rw [face_crossed_iff,face_crossed_iff]
  rfl

/-- Keep the same inside-to-outside endpoint coordinate on every lift
of a crossed edge. -/
def powerCutPositions (p : CutEdge v a S → EdgePosition) :
    CutEdge v (a^n) (powerCutSide v a n S) → EdgePosition :=
  p ∘ powerCutEdgeProjection v a n

/-- Each lifted copy of a triangle contributes precisely the length of
its projected triangle. -/
theorem cutFaceLength_power (p : CutEdge v a S → EdgePosition) (f : CoverCell v (a^n) 3) :
    cutFaceLength v (a^n) (powerCutSide v a n S) (powerCutPositions v a n p) f =
      cutFaceLength v a S p (powerCellProjection v a n f) := by
  apply cutFaceLength_mapSheet v (a^n) (powerCutSide v a n S)
    (powerCosetToCoset a n) (powerCosetToCoset_equivariant a n)
    (powerCutPositions v a n p) p f (fun _ => Iff.rfl)
  intro i j hi hj
  apply congrArg p
  exact Subtype.ext rfl

variable [Fintype V]

theorem mem_cutFaces_power {cut : FiniteCut (liftedGraph v a) S} (positive : 0 < n)
    {f : CoverCell v (a^n) 3} :
    f ∈ cutFaces v (a^n) (finiteCut_power v a n cut positive) ↔
      powerCellProjection v a n f ∈ cutFaces v a cut := by
  rw [mem_cutFaces_iff,mem_cutFaces_iff]
  exact powerFace_crossed_iff v a n f

/-- Hyperbolic length, like edge weight, multiplies by the degree of
the lift to a positive-power cyclic cover. -/
theorem cutTotalLength_power (cut : FiniteCut (liftedGraph v a) S) (positive : 0 < n)
    (infinite : Function.Injective (fun j : ℤ => a^j)) (p : CutEdge v a S → EdgePosition) :
    cutTotalLength v (a^n) (finiteCut_power v a n cut positive) (powerCutPositions v a n p) =
      (n : ℝ) * cutTotalLength v a cut p := by
  classical
  let upper := cutFaces v (a^n) (finiteCut_power v a n cut positive)
  let lower := cutFaces v a cut
  let F : CoverCell v (a^n) 3 → CoverCell v a 3 := powerCellProjection v a n
  let length := cutFaceLength v a S p
  have maps (f : CoverCell v (a^n) 3) (mem : f ∈ upper) : F f ∈ lower :=
    (mem_cutFaces_power v a n positive).mp mem
  have degree (f : CoverCell v a 3) (mem : f ∈ lower) :
      (upper.filter (fun c => F c = f)).card = n := by
    let eq : {c // c ∈ upper.filter (fun c => F c = f)} ≃ {c // F c = f} :=
      { toFun := fun c => ⟨c.val,(Finset.mem_filter.mp c.property).2⟩
        invFun := fun c => ⟨c.val,Finset.mem_filter.mpr
          ⟨(mem_cutFaces_power v a n positive).mpr (c.property.symm ▸ mem),c.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have card := (Nat.card_congr eq).trans (natCard_powerCellFiber v a n (by decide : 0 < 3) f positive infinite)
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at card
    exact card
  rw [cutTotalLength_eq_sum v (a^n) _ _ upper Finset.Subset.rfl,
    cutTotalLength_eq_sum v a cut p lower Finset.Subset.rfl]
  calc
    (∑ f ∈ upper, cutFaceLength v (a^n) (powerCutSide v a n S) (powerCutPositions v a n p) f) =
        ∑ f ∈ upper, length (F f) :=
      Finset.sum_congr rfl (fun f _ => cutFaceLength_power v a n p f)
    _ = ∑ f ∈ lower, ∑ c ∈ upper.filter (fun c => F c = f), length (F c) :=
      (Finset.sum_fiberwise_of_maps_to maps (fun c => length (F c))).symm
    _ = ∑ f ∈ lower, (n : ℝ) * length f := by
      apply Finset.sum_congr rfl
      intro f mem
      calc
        (∑ c ∈ upper.filter (fun c => F c = f), length (F c)) =
            ∑ _c ∈ upper.filter (fun c => F c = f), length f := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [(Finset.mem_filter.mp hc).2]
        _ = _ := by rw [Finset.sum_const,degree f mem,nsmul_eq_mul]
    _ = _ := (Finset.mul_sum lower length (n : ℝ)).symm

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.weight_power_cut
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.natCard_powerCellFiber
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_power
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutTotalLength_power
