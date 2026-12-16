import WellNestedWordProblem.AnnulusSplitting.PeriodicVertexSides
import WellNestedWordProblem.AnnulusSplitting.LabelMetric
import WellNestedWordProblem.AnnulusSplitting.OneEndedSides
import WNGeometryRelativeBoundaryColors

/-! The ideal boundary of either side of a shortest periodic track is
preconnected in a one-ended regular cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter Topology WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusIdealSideConnected {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {G T : Type} [Group G] {ev : T → G} {m : Marking ev}

local notation "O" => Geometry.wordDistance m
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

private theorem far_visual_directions_near_label_boundary (δ : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (L : Set G) (dir : G → X)
    (visual : ∀ x, (O).d x ((repr (dir x)).pt ((O).d 1 x)) ≤ 4 * δ) (k : ℕ) :
    ∃ R : ℕ, ∀ x ∈ L, R ≤ (O).d 1 x →
      ∃ y ∈ boundaryAccumulationOfLabels m L, Close y (dir x) k := by
  classical
  let _ : T2Space X := hausdorff_boundary m δ hyp
  let _ : CompactSpace X := compact_boundary m δ hyp
  let _ : SecondCountableTopology X := second_countable_boundary m δ hyp
  by_contra! bad
  choose x inL far misses using bad
  obtain ⟨p, φ, monotoneφ, limit⟩ := CompactSpace.tendsto_subseq (fun n => dir (x n))
  have atDepth (j : ℕ) : ∃ n, Close p (dir (x (φ n))) j ∧ j ≤ (O).d 1 (x (φ n)) := by
    have cone : ∀ᶠ n in atTop, Close p (dir (x (φ n))) j :=
      limit (cone_nhds δ hyp p j)
    have large : ∀ᶠ n in atTop, j ≤ φ n := monotoneφ.tendsto_atTop (eventually_ge_atTop j)
    exact (cone.and (large.mono (fun n hn => hn.trans (far (φ n))))).exists
  have accumulates : p ∈ boundaryAccumulationOfLabels m L := by
    intro j
    let l := j + 3 * δ
    obtain ⟨n, hp, long⟩ := atDepth l
    let g := x (φ n)
    let r := repr p
    let s := repr (dir g)
    let t := (O).d 1 g
    have aligned : (O).d (r.pt l) (s.pt l) ≤ 2 * δ := synchronized δ hyp r s l hp
    have lt : l ≤ t := long
    have segment : (O).d (s.pt l) (s.pt t) ≤ t - l := (s.iso l t lt).le
    have tracked : (O).d g (s.pt t) ≤ 4 * δ := visual g
    have step := ((O).triangle (r.pt l) (s.pt l) (s.pt t)).trans (Nat.add_le_add aligned segment)
    have finish := (O).triangle (r.pt l) (s.pt t) g
    rw [(O).symm (s.pt t) g] at finish
    have bound := finish.trans (Nat.add_le_add step tracked)
    refine ⟨l, by dsimp [l]; omega, g, inL (φ n), ?_⟩
    change Deep (Geometry.wordDistance m) 1 j (r.pt l) g
    unfold Deep
    rw [r.rad]
    change 2 * j + (O).d (r.pt l) g ≤ l + t
    dsimp only [l] at bound lt ⊢
    omega
  obtain ⟨n, hp, _⟩ := atDepth k
  exact misses (φ n) p accumulates hp

variable {V : Type} [Fintype V] [DecidableEq V]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
local notation "D" => liftedGraph v (1 : G)
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))

set_option maxHeartbeats 1500000 in
theorem LocallyShortestAxis.idealSide_isPreconnected {a : G} (A : LocallyShortestAxis v a)
    (P : AxisPoles m a) (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (i : Bool) : IsPreconnected (A.idealSide m i) := by
  classical
  let S := A.idealSide m i
  let A₀ := A.vertexSide i
  let label (x : Vertex) := x.2.out
  let size (x : Vertex) := (O).d 1 (label x)
  let _ : CompactSpace X := compact_boundary m δ hyp
  have compact : IsCompact S := (A.idealSide_properties P ambient dim δ hyp i).1.isCompact
  have labels : boundaryAccumulationOfLabels m (label '' A₀) = S :=
    (regionIdealBoundary_side_eq_labelBoundary v m A.positions dim i).symm
  have unbounded : Unbounded m := fun n => ⟨(repr P.positive).pt n, ((repr P.positive).rad n).ge⟩
  choose dir visual_ using visual m δ hyp unbounded
  apply isPreconnected_iff_preconnectedSpace.mpr
  apply preconnectedSpace_iff_clopen.mpr
  intro U clopen
  obtain ⟨k, uniform⟩ := compact_clopen_spacing m δ hyp compact U clopen
  let q := k + 2 * δ
  obtain ⟨R, closeToIdeal⟩ :=
    far_visual_directions_near_label_boundary δ hyp (label '' A₀) dir visual_ q
  rw [labels] at closeToIdeal
  have chooseColour (x : Vertex) : ∃ c : S, x ∈ A₀ → R ≤ size x → Close c.val (dir (label x)) q := by
    by_cases h : x ∈ A₀ ∧ R ≤ size x
    · obtain ⟨p, hp, close⟩ := closeToIdeal (label x) ⟨x, h.1, rfl⟩ h.2
      exact ⟨⟨p, hp⟩, fun _ _ => close⟩
    · refine ⟨⟨P.positive, A.poles_subset_idealSide P ambient dim δ hyp i (mem_insert _ _)⟩, ?_⟩
      exact fun inside far => (h ⟨inside, far⟩).elim
  choose colour near using chooseColour
  obtain ⟨L, edgeBound⟩ := exists_adjacent_label_bound v m
  let rad := max R (q + 2 * (4 * δ) + 2 * L)
  let F := (finite_label_ball (V := V) m rad).toFinset
  have farOfOutside {x : Vertex} (outside : x ∉ F) : rad < size x := by
    by_contra! small
    exact outside ((Set.Finite.mem_toFinset _).mpr small)
  have sameColour {x y : Vertex} (edge : (D).Adj x y)
      (inX : x ∈ A₀) (inY : y ∈ A₀) (outX : x ∉ F) (outY : y ∉ F) :
      colour x ∈ U ↔ colour y ∈ U := by
    have along := close_near_vertices m (label x) (label y) (dir (label x)) (dir (label y)) L (4 * δ) q
      (edgeBound edge) (visual_ (label x)) (visual_ (label y))
      ((le_max_right _ _).trans (farOfOutside outX).le)
    have left := near x inX ((le_max_left _ _).trans (farOfOutside outX).le)
    have right := near y inY ((le_max_left _ _).trans (farOfOutside outY).le)
    have depthEq : q = (k + δ) + δ := by dsimp [q]; omega
    rw [depthEq] at left along
    have first := both_comp δ hyp 1 (k + δ) left along
    exact uniform _ _ (both_comp δ hyp 1 k first
      (both_mono (by dsimp [q]; omega) (close_symm right)))
  have alongWalk {x y : Vertex} (w : (D).Walk x y)
      (inside : ∀ z ∈ w.support, z ∈ A₀ ∧ z ∉ F) : colour x ∈ U ↔ colour y ∈ U := by
    induction w with
    | nil => rfl
    | @cons x y z edge w ih =>
      have left := inside x (by simp)
      have next : ∀ u ∈ w.support, u ∈ A₀ ∧ u ∉ F := fun u hu => inside u (by simp [hu])
      have right := next y (by simp)
      exact (sameColour edge left.1 right.1 left.2 right.2).trans (ih next)
  obtain ⟨B, finiteB, paths⟩ := exists_regular_cut_same_side_walks_avoiding v a ambient oneEnd
    P.live A.finiteCut A.connected A.edge F
  let cap := finiteB.toFinset.sup size
  obtain ⟨Q, convex⟩ := P.exists_quasiconvex δ hyp
  have farVertex (p : S) : ∃ x ∈ A₀, x ∉ B ∧ (p ∈ U ↔ colour x ∈ U) := by
    have ideal := (mem_regionIdealBoundary_regular_side_iff v m a A.positions ambient dim δ Q hyp
      convex A.finiteCut A.edge i p.val).mp p.property
    obtain ⟨H, tracks⟩ := (nearTraceRegion_side_iff_vertex_labels v m A.positions dim i p.val).mp ideal
    let n := cap + R + k + δ + 2 * (4 * δ) + 2 * H + 1
    obtain ⟨x, inX, close⟩ := tracks n
    have rlen := (repr p.val).rad n
    have d := (O).triangle 1 (label x) ((repr p.val).pt n)
    rw [rlen, (O).symm (label x) ((repr p.val).pt n)] at d
    change (O).d ((repr p.val).pt n) (label x) ≤ H at close
    have large : n ≤ size x + H := d.trans (Nat.add_le_add_left close _)
    have outside : x ∉ B := by
      intro hx
      have small : size x ≤ cap := Finset.le_sup (f := size) (finiteB.mem_toFinset.mpr hx)
      dsimp [n] at large
      omega
    have rank : R ≤ size x := by dsimp [n] at large; omega
    have first := close_near_vertices m ((repr p.val).pt n) (label x) p.val (dir (label x)) H (4 * δ) (k + δ)
      close (by rw [rlen, (O).refl]; omega) (visual_ (label x)) (by rw [rlen]; dsimp [n]; omega)
    have second := close_symm (near x inX rank)
    exact ⟨x, inX, outside, uniform _ _ (both_comp δ hyp 1 k first (both_mono (by dsimp [q]; omega) second))⟩
  have constant (p q : S) : p ∈ U ↔ q ∈ U := by
    obtain ⟨x, hx, xB, px⟩ := farVertex p
    obtain ⟨y, hy, yB, qy⟩ := farVertex q
    have choosePath := paths i x y
    have sides : (if i then regularCutSide v a A.shore else (regularCutSide v a A.shore)ᶜ) = A₀ := by
      cases i <;> rfl
    rw [sides] at choosePath
    obtain ⟨w, all⟩ := choosePath hx hy xB yB
    exact px.trans ((alongWalk w all).trans qy.symm)
  rcases U.eq_empty_or_nonempty with empty | ⟨p, hp⟩
  · exact Or.inl empty
  · exact Or.inr (eq_univ_of_forall (fun q => (constant p q).mp hp))

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.idealSide_isPreconnected
