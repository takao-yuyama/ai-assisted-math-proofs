import WellNestedWordProblem.AnnulusSplitting.PowerCutDescent

/-! Invariance under the deck generator gives the vertex and edge
fibre constancy required to descend a cut from a power cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPowerDeckCuts {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) (n : ℕ)

def powerDeckVertex : Equiv.Perm (V × Geometry.Schreier.Vertex (a^n)) :=
  (Equiv.refl V).prodCongr (Geometry.Schreier.powerDeck a (a^n) n rfl)

theorem powerDeckVertex_projects (x : V × Geometry.Schreier.Vertex (a^n)) :
    powerGraphToCoset v a n (powerDeckVertex a n x) = powerGraphToCoset v a n x :=
  Prod.ext rfl (Geometry.Schreier.powerDeck_quotientOfPower (a := a) (n := n) rfl x.2)

theorem powerDeckVertex_adj {x y : V × Geometry.Schreier.Vertex (a^n)} (edge : (liftedGraph v (a^n)).Adj x y) :
    (liftedGraph v (a^n)).Adj (powerDeckVertex a n x) (powerDeckVertex a n y) := by
  refine ⟨edge.1,?_⟩
  change Geometry.Schreier.rightTranslate (a^n) (v.value x.1 y.1) (Geometry.Schreier.powerDeck a (a^n) n rfl x.2) =
    Geometry.Schreier.powerDeck a (a^n) n rfl y.2
  rw [← Geometry.Schreier.powerDeck_rightTranslate (a := a) (n := n) rfl,edge.2]

theorem powerDeckVertex_pow_projects (k : ℕ) (x : V × Geometry.Schreier.Vertex (a^n)) :
    powerGraphToCoset v a n ((powerDeckVertex a n ^ k) x) = powerGraphToCoset v a n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,powerDeckVertex_projects,ih]

theorem powerDeckVertex_pow_adj (k : ℕ) {x y : V × Geometry.Schreier.Vertex (a^n)}
    (edge : (liftedGraph v (a^n)).Adj x y) :
    (liftedGraph v (a^n)).Adj ((powerDeckVertex a n ^ k) x) ((powerDeckVertex a n ^ k) y) := by
  induction k with
  | zero => simpa using edge
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact powerDeckVertex_adj v a n ih

omit [DecidableEq V] in
theorem powerDeckVertex_pow_apply (k : ℕ) (x : V × Geometry.Schreier.Vertex (a^n)) :
    (powerDeckVertex a n ^ k) x = (x.1,(Geometry.Schreier.powerDeck a (a^n) n rfl ^ k) x.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
    rfl

omit [DecidableEq V] in
theorem powerDeckVertex_period : (powerDeckVertex (V := V) a n)^n = 1 := by
  apply Equiv.ext
  intro x
  change (powerDeckVertex (V := V) a n ^ n) x = x
  rw [powerDeckVertex_pow_apply,Geometry.Schreier.powerDeck_pow_index (a := a) (n := n) rfl]

theorem powerDeckVertex_fiber_orbit (positive : 0 < n)
    {x y : V × Geometry.Schreier.Vertex (a^n)} (equal : powerGraphToCoset v a n x = powerGraphToCoset v a n y) :
    ∃ k < n, (powerDeckVertex a n ^ k) x = y := by
  have first : x.1 = y.1 := congrArg (fun p : V × Geometry.Schreier.Vertex a => p.1) equal
  obtain ⟨k,hk,hit⟩ := Geometry.Schreier.quotientOfPower_fiber_orbit (a := a) rfl positive
    (congrArg (fun p : V × Geometry.Schreier.Vertex a => p.2) equal)
  exact ⟨k,hk,(powerDeckVertex_pow_apply a n k x).trans (Prod.ext first hit)⟩

/-- When the lower cover has a finite cut and the power cover has at
most two ends, deck translates of any finite cut have the same orientation
at infinity. -/
theorem powerDeckVertex_aligned_cuts [Fintype V] {U : Set (V × Geometry.Schreier.Vertex (a^n))}
    {B : Set (V × Geometry.Schreier.Vertex a)} (up : FiniteCut (liftedGraph v (a^n)) U)
    (down : FiniteCut (liftedGraph v a) B) (positive : 0 < n)
    (connected : (liftedGraph v (a^n)).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v (a^n)).end, Function.Injective f)
    (i j : ℕ) :
    FiniteDifference ((powerDeckVertex (V := V) a n ^ i) ⁻¹' U)
      ((powerDeckVertex (V := V) a n ^ j) ⁻¹' U) := by
  let _ := graphLocallyFinite v (a^n)
  let σ := powerDeckVertex (V := V) a n
  have invariant (k : ℕ) : (σ ^ k) ⁻¹' powerCutSide v a n B = powerCutSide v a n B := by
    ext x
    change powerGraphToCoset v a n ((σ ^ k) x) ∈ B ↔ powerGraphToCoset v a n x ∈ B
    rw [powerDeckVertex_pow_projects]
  have compare {W : Set (V × Geometry.Schreier.Vertex (a^n))}
      (same : FiniteDifference U W) (fixed : ∀ k : ℕ, (σ ^ k) ⁻¹' W = W) :
      FiniteDifference ((σ ^ i) ⁻¹' U) ((σ ^ j) ⁻¹' U) := by
    have first := same.preimage (σ ^ i).injective
    have second := same.preimage (σ ^ j).injective
    rw [fixed i] at first
    rw [fixed j] at second
    exact first.trans second.symm
  rcases up.same_or_complement connected noThree (finiteCut_power v a n down positive) with same | other
  · exact compare same invariant
  · exact compare other (fun k => by rw [preimage_compl,invariant k])

/-- A deck-invariant shore is the full preimage of its image. -/
theorem powerCutSide_image_of_invariant (positive : 0 < n) (U : Set (V × Geometry.Schreier.Vertex (a^n)))
    (fixed : ∀ x, (powerDeckVertex a n x) ∈ U ↔ x ∈ U) :
    powerCutSide v a n (powerGraphToCoset v a n '' U) = U := by
  have powers (k : ℕ) (x : V × Geometry.Schreier.Vertex (a^n)) :
      (powerDeckVertex a n ^ k) x ∈ U ↔ x ∈ U := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,fixed,ih]
  ext x
  constructor
  · rintro ⟨y,hy,projection⟩
    obtain ⟨k,_,hit⟩ := powerDeckVertex_fiber_orbit v a n positive projection
    exact hit ▸ (powers k y).mpr hy
  · intro hx
    exact ⟨x,hx,rfl⟩

variable {S : Set (V × Geometry.Schreier.Vertex a)}

def powerDeckCutEdge (k : ℕ) (e : CutEdge v (a^n) (powerCutSide v a n S)) :
    CutEdge v (a^n) (powerCutSide v a n S) := by
  let σ := (powerDeckVertex a n : Equiv.Perm (V × Geometry.Schreier.Vertex (a^n))) ^ k
  refine ⟨(σ e.val.1,σ e.val.2),powerDeckVertex_pow_adj v a n k e.property.1,?_,?_⟩
  · change powerGraphToCoset v a n (σ e.val.1) ∈ S
    rw [powerDeckVertex_pow_projects]
    exact e.property.2.1
  · change powerGraphToCoset v a n (σ e.val.2) ∉ S
    rw [powerDeckVertex_pow_projects]
    exact e.property.2.2

theorem powerCutEdgeProjection_deck (k : ℕ) (e : CutEdge v (a^n) (powerCutSide v a n S)) :
    powerCutEdgeProjection v a n (powerDeckCutEdge v a n k e) = powerCutEdgeProjection v a n e :=
  Subtype.ext (Prod.ext (powerDeckVertex_pow_projects v a n k e.val.1)
    (powerDeckVertex_pow_projects v a n k e.val.2))

theorem powerCutEdge_fiber_orbit (positive : 0 < n)
    {e d : CutEdge v (a^n) (powerCutSide v a n S)}
    (equal : powerCutEdgeProjection v a n e = powerCutEdgeProjection v a n d) :
    ∃ k < n, powerDeckCutEdge v a n k e = d := by
  have projectedSource : powerGraphToCoset v a n e.val.1 = powerGraphToCoset v a n d.val.1 :=
    congrArg (fun x : CutEdge v a S => x.val.1) equal
  obtain ⟨k,small,source⟩ := powerDeckVertex_fiber_orbit v a n positive projectedSource
  let e' := powerDeckCutEdge v a n k e
  have first : e'.val.1 = d.val.1 := source
  have projectedTarget : powerGraphToCoset v a n e'.val.2 = powerGraphToCoset v a n d.val.2 :=
    congrArg (fun x : CutEdge v a S => x.val.2) ((powerCutEdgeProjection_deck v a n k e).trans equal)
  have edge : (liftedGraph v (a^n)).Adj e'.val.1 d.val.2 := first.symm ▸ d.property.1
  exact ⟨k,small,Subtype.ext (Prod.ext first (powerLift_unique v a n e'.property.1 edge projectedTarget))⟩

theorem powerCutPositions_constant_of_deck (positive : 0 < n)
    (p : CutEdge v (a^n) (powerCutSide v a n S) → EdgePosition)
    (fixed : ∀ e, p (powerDeckCutEdge v a n 1 e) = p e) :
    ∀ e d, powerCutEdgeProjection v a n e = powerCutEdgeProjection v a n d → p e = p d := by
  have step (k : ℕ) (e : CutEdge v (a^n) (powerCutSide v a n S)) :
      powerDeckCutEdge v a n (k+1) e = powerDeckCutEdge v a n 1 (powerDeckCutEdge v a n k e) := by
    apply Subtype.ext
    let σ := powerDeckVertex (V := V) a n
    change ((σ ^ (k+1)) e.val.1,(σ ^ (k+1)) e.val.2) =
      ((σ ^ 1) ((σ ^ k) e.val.1),(σ ^ 1) ((σ ^ k) e.val.2))
    rw [pow_succ',pow_one,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  have powers (k : ℕ) (e : CutEdge v (a^n) (powerCutSide v a n S)) :
      p (powerDeckCutEdge v a n k e) = p e := by
    induction k with
    | zero =>
      have equal : powerDeckCutEdge v a n 0 e = e := by
        apply Subtype.ext
        change ((powerDeckVertex a n ^ 0) e.val.1,(powerDeckVertex a n ^ 0) e.val.2) = e.val
        simp
      rw [equal]
    | succ k ih =>
      rw [step,fixed,ih]
  intro e d equal
  obtain ⟨k,_,hit⟩ := powerCutEdge_fiber_orbit v a n positive equal
  exact (powers k e).symm.trans (congrArg p hit)

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.powerCutSide_image_of_invariant
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.powerCutPositions_constant_of_deck
