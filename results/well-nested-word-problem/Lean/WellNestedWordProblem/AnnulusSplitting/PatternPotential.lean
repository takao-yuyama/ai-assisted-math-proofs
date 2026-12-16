import WellNestedWordProblem.AnnulusSplitting.PatternCocycle
import WellNestedWordProblem.AnnulusSplitting.EssentialNormalPattern
import WellNestedWordProblem.AnnulusSplitting.TrackProperLine
import Mathlib.Topology.Instances.Int

/-! When the crossing cocycle has zero periods, the integer primitive on
vertices extends continuously over the cover. Away from finitely many
lifted simplices this extension is integer-valued. -/

namespace WellNestedWordProblem.GraphEnds

open SimpleGraph

variable {V : Type} {D : SimpleGraph V}

/-- A crossing with zero periods can be integrated from any base vertex. -/
theorem exists_potential_of_zero_periods (connected : D.Preconnected) (base : V) (f : V → V → ℤ)
    (closed : ∀ p : D.Walk base base, walkIntegral f p = 0) :
    ∃ h : V → ℤ, ∀ ⦃x y⦄, D.Adj x y → f x y = h y - h x := by
  classical
  let path (x : V) := (connected base x).some
  let h (x : V) := walkIntegral f (path x)
  refine ⟨h,fun x y e => ?_⟩
  let back := (connected y base).some
  have one := closed ((path x).append (back.cons e))
  have two := closed ((path y).append back)
  simp only [walkIntegral_append,walkIntegral_cons] at one two
  change f x y = walkIntegral f (path y) - walkIntegral f (path x)
  omega

end WellNestedWordProblem.GraphEnds

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology BigOperators

variable {V G P : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPatternPotential : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

open WellNestedWordProblem.Geometry.NormalPattern

variable {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P} {sign : P → V → ℤ}

/-- An integer primitive for the edge-crossing cocycle of a normal pattern. -/
structure PatternPotential (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (sign : P → V → ℤ) where
  vertexValue : V × Geometry.Schreier.Vertex a → ℤ
  alongEdge {x y : V × Geometry.Schreier.Vertex a} (e : (liftedGraph v a).Adj x y) :
    s.signedEdgeCrossing sign x y = vertexValue y - vertexValue x

namespace PatternPotential

noncomputable section

variable (H : PatternPotential s sign)

/-- Affine interpolation of the integer primitive. -/
def affineHeight : C(CosetCover v a, ℝ) :=
  ⟨v.affineExtension (fun u => (H.vertexValue u : ℝ)),v.continuous_affineExtension _⟩

theorem affineHeight_vertex (u : V × Geometry.Schreier.Vertex a) :
    H.affineHeight (fiberAtVertex v a u.1 u.2).val = H.vertexValue u := by
  rcases u with ⟨i,t⟩
  exact v.affineExtension_vertex (fun u => (H.vertexValue u : ℝ)) i t

private theorem affineHeight_diff_at_active (p : CosetCover v a) (u : V × Geometry.Schreier.Vertex a)
    (hu : activeVertex v a p u) :
    H.affineHeight p =
      (H.vertexValue u : ℝ) + v.affineExtension
        (fun w => (s.signedEdgeCrossing sign u w : ℝ)) p := by
  have sum := p.1.property.2.1
  change (∑ j : V, p.1.val j * (H.vertexValue (vertexAt v a p j) : ℝ)) =
    (H.vertexValue u : ℝ) + ∑ j : V, p.1.val j * (s.signedEdgeCrossing sign u (vertexAt v a p j) : ℝ)
  calc
    _ = ∑ j : V, p.1.val j * ((H.vertexValue u : ℝ) +
        (s.signedEdgeCrossing sign u (vertexAt v a p j) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases positive : 0 < p.1.val j
      · by_cases eq : j = u.1
        · have same := activeVertex_injective v a hu (activeVertex_at v a positive) eq.symm
          rw [← same]
          simp
        · have edge := H.alongEdge (activeVertex_adj v a hu (activeVertex_at v a positive) (Ne.symm eq))
          rw [edge,Int.cast_sub]
          ring
      · rw [le_antisymm (le_of_not_gt positive) (p.1.property.1 j)]
        simp
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,sum,one_mul]

/-- The primitive lifts the continuous circle map associated to the oriented pattern. -/
theorem affineHeight_lifts_circle [Finite P] (orient : s.Coorientation sign) (p : CosetCover v a) :
    (H.affineHeight p : AddCircle (1 : ℝ)) = (s.crossingCocycle orient).circleHeight p := by
  obtain ⟨i,hi⟩ := exists_positive K p.1
  let u := vertexAt v a p i
  have integer : ((H.vertexValue u : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨H.vertexValue u,by simp⟩
  rw [H.affineHeight_diff_at_active p u (activeVertex_at v a hi), AddCircle.coe_add, integer, zero_add,
    (s.crossingCocycle orient).circleHeight_of_star hi]
  rfl

/-- Vertices incident to the ambient edges used by the pattern. -/
def edgeEndpoints (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P) :
    Set (V × Geometry.Schreier.Vertex a) :=
  {u | ∃ p : P, (s.edge p).HasVertex u}

theorem finite_edgeEndpoints [Finite P] : (edgeEndpoints s).Finite := by
  let vertex (i : Σ p : P, (s.edge p).base.val) :
      V × Geometry.Schreier.Vertex a := (i.2.val,(s.edge i.1).sheet i.2)
  apply (Set.finite_range vertex).subset
  rintro u ⟨p,endVertex⟩
  exact ⟨⟨p,⟨u.1,endVertex.member⟩⟩,Prod.ext rfl endVertex.sheet⟩

private def vertexNeighborhood (I : Set (V × Geometry.Schreier.Vertex a)) : Set (CosetCover v a) :=
  ⋃ z : {z : (V × Geometry.Schreier.Vertex a) × Finset V //
      z.1 ∈ I ∧ z.2 ∈ K.faces ∧ z.1.1 ∈ z.2},
    Set.range (v.liftFace z.property.2.1 z.property.2.2 z.val.1.2)

private theorem isCompact_vertexNeighborhood {I : Set (V × Geometry.Schreier.Vertex a)} (small : I.Finite) :
    IsCompact (vertexNeighborhood (v := v) I) := by
  let support : Set ((V × Geometry.Schreier.Vertex a) × Finset V) :=
    {z | z.1 ∈ I ∧ z.2 ∈ K.faces ∧ z.1.1 ∈ z.2}
  have finite : support.Finite :=
    (small.prod (Set.finite_univ : (univ : Set (Finset V)).Finite)).subset (fun _ hz => ⟨hz.1,mem_univ _⟩)
  let _ : Finite support := finite.to_subtype
  change IsCompact (⋃ z : support, Set.range (v.liftFace z.property.2.1 z.property.2.2 z.val.1.2))
  refine isCompact_iUnion (ι := support) ?_
  intro z
  let _ : CompactSpace (simplex z.val.2) := isCompact_iff_compactSpace.mp (simplex_compact _)
  exact isCompact_range (v.liftFace z.property.2.1 z.property.2.2 z.val.1.2).continuous

private theorem mem_vertexNeighborhood_of_active {I : Set (V × Geometry.Schreier.Vertex a)}
    {p : CosetCover v a} {u : V × Geometry.Schreier.Vertex a} (active : activeVertex v a p u) (hu : u ∈ I) :
    p ∈ vertexNeighborhood (v := v) I := by
  let cell := positiveSupport v a p
  have face := positiveSupport_face v a p
  have hi : u.1 ∈ cell := (mem_positiveSupport v a).mpr active.1
  refine mem_iUnion.mpr ⟨⟨(u,cell),hu,face,hi⟩, ⟨⟨p.1.val,point_mem_supportSimplex v a p⟩,?_⟩⟩
  change v.liftFace face hi u.2 ⟨p.1.val,point_mem_supportSimplex v a p⟩ = p
  rw [← active.2]
  exact v.liftFace_at_point face (point_mem_supportSimplex v a p) active.1

private theorem affineExtension_zero_outside {I : Set (V × Geometry.Schreier.Vertex a)}
    (F : V × Geometry.Schreier.Vertex a → ℝ) (zero : ∀ u ∉ I, F u = 0)
    {p : CosetCover v a} (outside : p ∉ vertexNeighborhood (v := v) I) :
    v.affineExtension F p = 0 := by
  unfold Voltage.affineExtension
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : 0 < p.1.val i
  · have off : vertexAt v a p i ∉ I := fun h =>
      outside (mem_vertexNeighborhood_of_active (activeVertex_at v a hi) h)
    change p.1.val i * F (vertexAt v a p i) = 0
    rw [zero _ off,mul_zero]
  · rw [le_antisymm (le_of_not_gt hi) (p.1.property.1 i),zero_mul]

private def crossingNeighborhood : Set (CosetCover v a) :=
  vertexNeighborhood (v := v) (edgeEndpoints s)

private theorem isCompact_crossingNeighborhood [Finite P] :
    IsCompact (crossingNeighborhood (s := s)) :=
  isCompact_vertexNeighborhood (v := v) (finite_edgeEndpoints (s := s))

private theorem affineHeight_outside {p : CosetCover v a} (hp : p ∉ crossingNeighborhood (s := s)) :
    ∃ n : ℤ, H.affineHeight p = (n : ℝ) := by
  obtain ⟨i,hi⟩ := exists_positive K p.1
  let u := vertexAt v a p i
  have active := activeVertex_at v a hi
  have no : u ∉ edgeEndpoints s := fun hit => hp (mem_vertexNeighborhood_of_active active hit)
  have vanishes (q : V × Geometry.Schreier.Vertex a) : s.signedEdgeCrossing sign u q = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro r
    have outside : ¬ (s.edge r).HasVertex u := fun hu => no ⟨r,hu⟩
    simp [NormalType.pointCrossing,outside]
  refine ⟨H.vertexValue u,?_⟩
  rw [H.affineHeight_diff_at_active p u active]
  simp [Voltage.affineExtension,vanishes]

end

end PatternPotential

/-- At sufficiently far ends the height has fixed integer values whose
difference defines the index of the proper path. -/
def StableAffineIndex (f : ℝ → ℝ) (n : ℤ) : Prop :=
  ∃ l r : ℝ, l ≤ r ∧ ∃ m k : ℤ, (∀ t ≤ l, f t = (m : ℝ)) ∧
    (∀ t ≥ r, f t = (k : ℝ)) ∧ n = k - m

theorem StableAffineIndex.unique {f : ℝ → ℝ} {n k : ℤ} (one : StableAffineIndex f n)
    (two : StableAffineIndex f k) : n = k := by
  obtain ⟨l,r,_,a,b,ha,hb,hd⟩ := one
  obtain ⟨l',r',_,a',b',ha',hb',hd'⟩ := two
  have left := (ha _ (min_le_left l l')).symm.trans (ha' _ (min_le_right l l'))
  have right := (hb _ (le_max_left r r')).symm.trans (hb' _ (le_max_right r r'))
  have leq : a = a' := by exact_mod_cast left
  have req : b = b' := by exact_mod_cast right
  omega

private theorem StableAffineIndex.congr_tails {f g : ℝ → ℝ} {n : ℤ} {l r : ℝ}
    (stable : StableAffineIndex f n) (left : ∀ t ≤ l, f t = g t) (right : ∀ t ≥ r, f t = g t) :
    StableAffineIndex g n := by
  obtain ⟨L,R,ordered,k,m,lo,hi,eq⟩ := stable
  refine ⟨min L l,max R r,(min_le_left _ _).trans (ordered.trans (le_max_left _ _)),k,m,
    fun t ht => (left t (ht.trans (min_le_right _ _))).symm.trans (lo t (ht.trans (min_le_left _ _))),
    fun t ht => (right t ((le_max_right _ _).trans ht)).symm.trans (hi t ((le_max_left _ _).trans ht)),eq⟩

private theorem integer_image_eq {X : Type*} [TopologicalSpace X] {U : Set X}
    (conn : IsPreconnected U) {f : X → ℝ} (cont : ContinuousOn f U)
    (ints : ∀ x ∈ U, ∃ n : ℤ, f x = (n : ℝ)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  let castInt := ((↑) : ℤ → ℝ)
  let T := castInt ⁻¹' (f '' U)
  have sub : f '' U ⊆ Set.range castInt := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨n,hn⟩ := ints w hw
    exact ⟨n,hn.symm⟩
  have connectedImage : IsPreconnected (castInt '' T) := by
    rw [image_preimage_eq_of_subset sub]
    exact conn.image f cont
  have same : T.Subsingleton :=
    (Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isPreconnected_image.mp connectedImage).subsingleton
  obtain ⟨m,hm⟩ := ints x hx
  obtain ⟨n,hn⟩ := ints y hy
  have equ : m = n := same ⟨x,hx,hm⟩ ⟨y,hy,hn⟩
  rw [hm,hn,equ]

private theorem common_affineIndex {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {F : ℝ × Y → ℝ} (cont : Continuous F) {C : Set (ℝ × Y)} (compact : IsCompact C)
    (outside : ∀ p ∉ C, ∃ n : ℤ, F p = (n : ℝ)) (y₀ : Y) :
    ∃ n, ∀ y, StableAffineIndex (fun t => F (t,y)) n := by
  let proj := Prod.fst '' C
  have small : IsCompact proj := compact.image continuous_fst
  obtain ⟨L,lower⟩ := small.bddBelow
  obtain ⟨R,upper⟩ := small.bddAbove
  let l := min L R - 1
  let r := max L R + 1
  have left {t : ℝ} (ht : t ≤ l) (y : Y) : (t,y) ∉ C := by
    intro point
    have bound : L ≤ t := lower ⟨(t,y),point,rfl⟩
    dsimp [l] at ht
    linarith [min_le_left L R]
  have right {t : ℝ} (ht : t ≥ r) (y : Y) : (t,y) ∉ C := by
    intro point
    have bound : t ≤ R := upper ⟨(t,y),point,rfl⟩
    dsimp [r] at ht
    linarith [le_max_right L R]
  obtain ⟨m,hm⟩ := outside (l,y₀) (left le_rfl y₀)
  obtain ⟨k,hk⟩ := outside (r,y₀) (right le_rfl y₀)
  refine ⟨k - m,fun y => ⟨l,r,?_,m,k,?_,?_,rfl⟩⟩
  · dsimp [l,r]
    linarith [min_le_left L R,le_max_left L R]
  · intro t ht
    have equal := integer_image_eq ((isPreconnected_Iic (a := l)).prod (isPreconnected_univ (α := Y)))
      cont.continuousOn (fun p hp => outside p (left hp.1 p.2))
      (show (t,y) ∈ Iic l ×ˢ (univ : Set Y) from ⟨ht,mem_univ _⟩)
      (show (l,y₀) ∈ Iic l ×ˢ (univ : Set Y) from ⟨self_mem_Iic,mem_univ _⟩)
    exact equal.trans hm
  · intro t ht
    have equal := integer_image_eq ((isPreconnected_Ici (a := r)).prod (isPreconnected_univ (α := Y)))
      cont.continuousOn (fun p hp => outside p (right hp.1 p.2))
      (show (t,y) ∈ Ici r ×ˢ (univ : Set Y) from ⟨ht,mem_univ _⟩)
      (show (r,y₀) ∈ Ici r ×ˢ (univ : Set Y) from ⟨self_mem_Ici,mem_univ _⟩)
    exact equal.trans hk

namespace PatternPotential

variable (H : PatternPotential s sign) [Finite P]

/-- The stable affine index is defined for every continuous proper curve. -/
theorem existsUnique_affineIndex (γ : C(ℝ, CosetCover v a)) (proper : IsProperMap γ) :
    ∃! n, StableAffineIndex (fun t => H.affineHeight (γ t)) n := by
  let F (p : ℝ × Unit) := H.affineHeight (γ p.1)
  let C := (γ ⁻¹' crossingNeighborhood (s := s)) ×ˢ (univ : Set Unit)
  have compact : IsCompact C := (proper.isCompact_preimage isCompact_crossingNeighborhood).prod isCompact_univ
  obtain ⟨n,constant⟩ := common_affineIndex (F := F) ((H.affineHeight.continuous.comp γ.continuous).comp continuous_fst)
    compact (fun p hp => H.affineHeight_outside (fun hit => hp ⟨hit,mem_univ _⟩)) ()
  exact ⟨n,constant (),fun _ other => other.unique (constant ())⟩

/-- All slices of a continuous proper homotopy have the same stable affine index. -/
theorem common_affineIndex_properHomotopy (F : C(ℝ × unitInterval, CosetCover v a))
    (proper : IsProperMap F) :
    ∃ n, ∀ t : unitInterval, StableAffineIndex (fun r => H.affineHeight (F (r,t))) n :=
  common_affineIndex (H.affineHeight.continuous.comp F.continuous)
    (proper.isCompact_preimage isCompact_crossingNeighborhood) (fun _ hp => H.affineHeight_outside hp) 0

/-- Erasing a corner component preserves the affine index on every
continuous proper curve. The two chosen heights coincide outside a
compact set because the correction is supported at finitely many vertices. -/
theorem eraseComponent_affineIndex {T : Type} {ev : T → G} (m : MullerSchupp.CenterGeometry.Marking ev)
    (oneEnd : Geometry.RayBoundary.OneEnded ev) [SimplyConnectedSpace (Presentation.RegularCover v)]
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ path : (baseGraph K).Walk b b, walkValue v path = ev t)
    (orient : s.Coorientation sign) {root : P} {u : V × Geometry.Schreier.Vertex a}
    (atCorner : ∀ p, s.arcGraph.Reachable root p → (s.edge p).HasVertex u) :
    ∃ J : PatternPotential (s.eraseComponent root) (fun p => sign p.val),
      ∀ (γ : C(ℝ, CosetCover v a)), IsProperMap γ → ∀ n : ℤ,
        StableAffineIndex (fun t => H.affineHeight (γ t)) n ↔
          StableAffineIndex (fun t => J.affineHeight (γ t)) n := by
  obtain ⟨correction,finite,edgeCorrection⟩ :=
    NormalType.eraseComponent_crossing_potential m oneEnd connected loops a s orient atCorner
  let J : PatternPotential (s.eraseComponent root) (fun p => sign p.val) :=
    ⟨fun z => H.vertexValue z - correction z,fun e => by
      have first := H.alongEdge e
      have second := edgeCorrection e
      omega⟩
  have diff (p : CosetCover v a) :
      J.affineHeight p = H.affineHeight p - v.affineExtension (fun z => (correction z : ℝ)) p := by
    simp only [affineHeight,ContinuousMap.coe_mk,Voltage.affineExtension,J,Int.cast_sub,mul_sub,
      Finset.sum_sub_distrib]
  let I := {z | correction z ≠ 0}
  let C := vertexNeighborhood (v := v) I
  have compact : IsCompact C := isCompact_vertexNeighborhood finite
  refine ⟨J,fun γ proper n => ?_⟩
  have small := proper.isCompact_preimage compact
  obtain ⟨l,lower⟩ := small.bddBelow
  obtain ⟨r,upper⟩ := small.bddAbove
  have agree {t : ℝ} (off : γ t ∉ C) : H.affineHeight (γ t) = J.affineHeight (γ t) := by
    rw [diff,affineExtension_zero_outside _ (fun z hz => by
      have zero : correction z = 0 := not_not.mp hz
      simp [zero]) off,sub_zero]
  have left (t : ℝ) (ht : t ≤ l-1) : H.affineHeight (γ t) = J.affineHeight (γ t) := by
    apply agree
    intro member
    have bound : l ≤ t := lower member
    linarith
  have right (t : ℝ) (ht : t ≥ r+1) : H.affineHeight (γ t) = J.affineHeight (γ t) := by
    apply agree
    intro member
    have bound : t ≤ r := upper member
    linarith
  exact ⟨fun stable => stable.congr_tails left right,fun stable =>
    stable.congr_tails (fun t ht => (left t ht).symm) (fun t ht => (right t ht).symm)⟩

end PatternPotential

omit [Fintype V] in
/-- The integral along a finite portion of a proper edge path is the
difference of the potential at its endpoints. -/
theorem PatternPotential.interval_crossings_eq (H : PatternPotential s sign)
    (line : ProperLine (liftedGraph v a)) (i : ℤ) (n : ℕ) :
    ((List.range n).map (fun j : ℕ =>
      s.signedEdgeCrossing sign (line.atV (i + j)) (line.atV (i + j + 1)))).sum =
      H.vertexValue (line.atV (i + n)) - H.vertexValue (line.atV i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton,
      show i + ((n+1 : ℕ) : ℤ) = i + (n : ℤ) + 1 by omega]
    have step : s.signedEdgeCrossing sign (line.atV (i+n)) (line.atV (i+n+1)) =
        H.vertexValue (line.atV (i+n+1)) - H.vertexValue (line.atV (i+n)) := by
      rcases line.step (i+n) with same | adj
      · simp only [same,s.signedEdgeCrossing_diag,sub_self]
      · exact H.alongEdge adj
    rw [step]
    omega

/-- The exact crossing cocycle of an essential edge pattern also has a
nonzero stable index on an actual continuous proper path. -/
theorem EssentialForEdgePaths.exists_nonzero_affineIndex [Finite P]
    (essential : EssentialForEdgePaths v a s) (connected : (liftedGraph v a).Preconnected) :
    ∃ sign, s.Coorientation sign ∧ ∃ (H : PatternPotential s sign) (γ : C(ℝ, CosetCover v a))
      (n : ℤ), IsProperMap γ ∧ n ≠ 0 ∧ StableAffineIndex (fun t => H.affineHeight (γ t)) n := by
  obtain ⟨sign,orient,zeros,line,index,nonzero,N,crosses⟩ := essential
  obtain ⟨h,dh⟩ := exists_potential_of_zero_periods connected (line.atV 0)
    (s.signedEdgeCrossing sign) (zeros _)
  let H : PatternPotential s sign := ⟨h,fun e => dh e⟩
  let γ := realizeLine v a line
  have proper := isProperMap_realizeLine v a line
  obtain ⟨n,stable,_⟩ := H.existsUnique_affineIndex γ proper
  have stable' := stable
  obtain ⟨l,r,_,low,high,atLow,atHigh,hn⟩ := stable'
  obtain ⟨k,large⟩ := exists_nat_gt (max (-l) r)
  let m := max N k
  have more : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right N k)
  have farLeft : ((Int.negSucc m : ℤ) : ℝ) ≤ l := by
    simp only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one]
    linarith [le_max_left (-l) r]
  have farRight : r ≤ (m : ℝ) := by linarith [le_max_right (-l) r]
  have lower := atLow _ farLeft
  have upper := atHigh _ farRight
  change H.affineHeight (realizeLine v a line ((Int.negSucc m : ℤ) : ℝ)) = _ at lower
  change H.affineHeight (realizeLine v a line (((m : ℤ) : ℝ))) = _ at upper
  rw [realizeLine_int,H.affineHeight_vertex] at lower upper
  have lo : H.vertexValue (line.atV (.negSucc m)) = low := by exact_mod_cast lower
  have hi : H.vertexValue (line.atV (m : ℤ)) = high := by exact_mod_cast upper
  have count := H.interval_crossings_eq line (.negSucc m) (m+m+1)
  rw [show Int.negSucc m + ((m+m+1 : ℕ) : ℤ) = (m : ℤ) by omega, hi,lo,← hn] at count
  have walk := crosses m m (le_max_left N k) (le_max_left N k)
  have eq : n = index := count.symm.trans walk
  exact ⟨sign,orient,H,γ,n,proper,fun zero => nonzero (eq.symm.trans zero),stable⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.GraphEnds.exists_potential_of_zero_periods
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.PatternPotential.affineHeight_lifts_circle
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.PatternPotential.common_affineIndex_properHomotopy
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.PatternPotential.eraseComponent_affineIndex
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.EssentialForEdgePaths.exists_nonzero_affineIndex
