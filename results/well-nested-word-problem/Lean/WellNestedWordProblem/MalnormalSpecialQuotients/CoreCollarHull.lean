import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWordGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexOrbitStabilizer

/-! The union of core and boundary translates has uniform geodesic
tracking. Enlarging the core by sufficiently deep boundary subgroups
therefore preserves quasiconvexity. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
open scoped Pointwise

variable {G I V : Type} [Group G] [MulAction G V]
variable {H : Subgroup G} {R : I → Subgroup G}
variable {D : Distance V}
variable (B : Set V) (A : I → Set V)
local notation "J" => coreCollarJoin H R

theorem core_le_join : H ≤ J := fun _ hg => Subgroup.subset_closure (Or.inl hg)

theorem boundary_le_join (i : I) : R i ≤ J :=
  fun _ hg => Subgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, hg⟩))

theorem prefix_mem_join (w : CoreCollarWord H R) (i : ℕ) : w.prefixValue i ∈ J := by
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hg
  exact (coreCollarJoin H R).mul_mem (core_le_join s.core.property) (boundary_le_join _ s.boundary.property)

theorem boundary_mover_mem_join (w : CoreCollarWord H R) (i : ℕ) (hi : i < w.letters.length) :
    w.boundaryMover i hi ∈ J :=
  (coreCollarJoin H R).mul_mem (prefix_mem_join w i) (core_le_join w.letters[i].core.property)

/-- The saturation of the chosen carrier pieces by the enlarged group. -/
def carrierHull (S : Subgroup G) : Set V :=
  {x | ∃ g : S, ∃ y ∈ B ∪ ⋃ i, A i, g.val • y = x}

theorem core_translate_in_hull (g : G) (hg : g ∈ J) :
    g • B ⊆ carrierHull B A J := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨g, hg⟩, x, Or.inl hx, rfl⟩

theorem boundary_translate_in_hull (g : G) (hg : g ∈ J) (i : I) :
    g • A i ⊆ carrierHull B A J := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨g, hg⟩, x, Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩), rfl⟩

theorem carrier_hull_stays (S : Subgroup G) (g : G) (hg : g ∈ S) :
    g • carrierHull B A S = carrierHull B A S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨h, y, hy, rfl⟩, rfl⟩
    exact ⟨⟨g * h.val, S.mul_mem hg h.property⟩, y, hy, mul_smul ..⟩
  · rintro _ ⟨h, y, hy, rfl⟩
    refine ⟨(g⁻¹ * h.val) • y, ⟨⟨_, S.mul_mem (S.inv_mem hg) h.property⟩, y, hy, rfl⟩, ?_⟩
    change g • ((g⁻¹ * h.val) • y) = h.val • y
    simp only [mul_smul, smul_inv_smul]

theorem carrier_hull_has_finite_orbit_bank [Finite I]
    (localCore : HasOrbitBank H B) (localBoundary : ∀ i, HasOrbitBank (R i) (A i)) :
    HasOrbitBank J (carrierHull B A J) := by
  obtain ⟨K, hK, chooseCore, coreEq⟩ := localCore
  choose L hL chooseBoundary boundaryEq using localBoundary
  let _ : Finite K := hK
  let _ (i : I) : Finite (L i) := hL i
  let chooseSite : K ⊕ (Σ i, L i) → V :=
    Sum.elim chooseCore (fun s => chooseBoundary s.1 s.2)
  refine ⟨_, inferInstance, chooseSite, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨q, g, rfl⟩
    refine ⟨g, chooseSite q, ?_, rfl⟩
    rcases q with k | ⟨i, l⟩
    · exact Or.inl (coreEq ▸ ⟨k, 1, one_smul ..⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, boundaryEq i ▸ ⟨l, 1, one_smul ..⟩⟩)
  · rintro _ ⟨g, y, hy, rfl⟩
    rcases hy with hy | hy
    · obtain ⟨k, h, rfl⟩ := coreEq.symm ▸ hy
      exact ⟨Sum.inl k, ⟨g.val * h.val, (coreCollarJoin H R).mul_mem g.property (core_le_join h.property)⟩, mul_smul ..⟩
    · obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨l, h, rfl⟩ := (boundaryEq i).symm ▸ hy
      exact ⟨Sum.inr ⟨i, l⟩, ⟨g.val * h.val, (coreCollarJoin H R).mul_mem g.property (boundary_le_join i h.property)⟩,
        mul_smul ..⟩

private theorem arc_near_invariant_translate (S : Subgroup G) (Y : Set V)
    (stable : ∀ g ∈ S, g • Y = Y)
    (iso : ∀ (g : G) x y, D.d (g • x) (g • y) = D.d x y) {x y : V} {Q : ℕ}
    (near : ArcNear D Y x y Q) (g : S) :
    ArcNear D Y (g.val • x) (g.val • y) Q := by
  intro a h₀ h₁ i hi
  let b : Arc D := ⟨a.n, fun j => g.val⁻¹ • a.v j, fun k l hkl hln =>
    (iso g.val⁻¹ _ _).trans (a.iso k l hkl hln)⟩
  have first : b.first = x := by
    change g.val⁻¹ • a.first = x
    rw [h₀, inv_smul_smul]
  have last : b.last = y := by
    change g.val⁻¹ • a.last = y
    rw [h₁, inv_smul_smul]
  obtain ⟨z, hz, close⟩ := near b first last i hi
  refine ⟨g.val • z, stable g.val g.property ▸ Set.smul_mem_smul_set hz, ?_⟩
  have read := iso g.val (b.v i) z
  change D.d (g.val • (g.val⁻¹ • a.v i)) (g.val • z) = D.d (b.v i) z at read
  rw [smul_inv_smul] at read
  exact le_trans read.le close

theorem carrier_hull_is_quasiconvex
    (stays : H ≤ MulAction.stabilizer G B)
    (boundary : ∀ i, R i ≤ MulAction.stabilizer G (A i))
    (contains : ∀ i, H ⊓ MulAction.stabilizer G (A i) ≤ R i)
    (distinct : ∀ i j (g : H), g.val • A i = A j → i = j)
    (geo : Geodesic D) (iso : ∀ (g : G) x y, D.d (g • x) (g • y) = D.d x y)
    (cvB : Convex D B) (cvA : ∀ i, Convex D (A i)) (meets : ∀ i, (B ∩ A i).Nonempty)
    (C M : ℕ) (hyp : Rips.FourPoint D C)
    (far : ∀ i (r : R i), r.val ∉ H → ∀ x ∈ B, ∀ y ∈ B,
      2 * allowance C 0 M + max M (3*C) < D.d x (r.val • y))
    (overlap : ∀ (g h : G) i j, g • A i ≠ h • A j → OverlapBound D (g • A i) (h • A j) (4*C) M) :
    SetConvex D (carrierHull B A J) (25*C) := by
  let Y := carrierHull B A J
  have baseToTranslated (g : J) (x y : V) (hx : x ∈ B) (hy : y ∈ B) :
      ArcNear D Y x (g.val • y) (0 + 21*C) := by
    obtain ⟨w, hw, reduced⟩ := reduced_word_for_core_collar_join _ contains g.val g.property
    obtain ⟨c, core, red, _⟩ := corridor_of_core_collar_word B A w stays boundary distinct
      geo iso cvB cvA meets x C M M far overlap reduced
    refine corridor_near c geo hyp Y ?_ ?_ x (g.val • y) ?_ ?_
    · intro i _
      rw [core i]
      exact core_translate_in_hull B A _ (prefix_mem_join w i)
    · intro i hi
      rw [red i hi]
      exact boundary_translate_in_hull B A _ (boundary_mover_mem_join w i hi) _
    · rw [core, moved_core_at_start]
      exact hx
    · rw [core, moved_core_at_end B w stays, hw]
      exact Set.smul_mem_smul_set hy
  have between (g h : J) (x y : V) (hx : x ∈ B) (hy : y ∈ B) :
      ArcNear D Y (g.val • x) (h.val • y) (0 + 21*C) := by
    have step := baseToTranslated (g⁻¹ * h) x y hx hy
    have translated := arc_near_invariant_translate J Y (carrier_hull_stays B A J) iso step g
    change ArcNear D Y (g.val • x) (g.val • ((g.val⁻¹ * h.val) • y)) _ at translated
    rwa [mul_smul, smul_inv_smul] at translated
  have anchor (g : J) (x : V) (hx : x ∈ B ∪ ⋃ i, A i) :
      ∃ z ∈ B, ArcNear D Y (g.val • x) (g.val • z) 0 ∧ ArcNear D Y (g.val • z) (g.val • x) 0 := by
    have both (T : Set V) (cv : Convex D T) (inc : g.val • T ⊆ Y)
        (z : V) (hz : z ∈ B) (xT : x ∈ T) (zT : z ∈ T) :
        ∃ z ∈ B, ArcNear D Y (g.val • x) (g.val • z) 0 ∧ ArcNear D Y (g.val • z) (g.val • x) 0 :=
      let near := convex_has_zero_tracking (convex_translate_of_isometric iso cv g.val)
      ⟨z, hz, from_carrier (Set.smul_mem_smul_set xT) (Set.smul_mem_smul_set zT) near inc,
        from_carrier (Set.smul_mem_smul_set zT) (Set.smul_mem_smul_set xT) near inc⟩
    rcases hx with hx | hx
    · exact both B cvB (core_translate_in_hull B A _ g.property) x hx hx hx
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨z, hz, zi⟩ := meets i
      exact both (A i) (cvA i) (boundary_translate_in_hull B A _ g.property i) z hz hi zi
  intro a h₀ h₁ i hi
  obtain ⟨g, x, hx, gx⟩ := h₀
  obtain ⟨h, y, hy, hy'⟩ := h₁
  obtain ⟨s, hs, left, _⟩ := anchor g x hx
  obtain ⟨t, ht, _, right⟩ := anchor h y hy
  have middle := between g h s t hs ht
  have first := join_near geo C hyp Y _ _ _ _
    (arc_near_mono left (show 0 ≤ 0 + 21*C by omega)) middle
  have last := join_near geo C hyp Y _ _ _ _ first
    (arc_near_mono right (show 0 ≤ 0 + 21*C + 2*C by omega))
  exact arc_near_mono last (by omega) a gx.symm hy'.symm i hi

end WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord.carrier_hull_has_finite_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord.carrier_hull_is_quasiconvex
