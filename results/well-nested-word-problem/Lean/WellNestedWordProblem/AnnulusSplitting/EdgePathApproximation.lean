import WellNestedWordProblem.AnnulusSplitting.PresentationMonodromy
import WNPolyhedronStarPaths
import Mathlib.Topology.Subpath

/-! The geometric realization and its edge paths have the same path classes
between vertices. This uses the pullback of the open-star cover to the interval. -/

namespace WellNestedWordProblem.AnnulusSplitting.Presentation

open SimpleGraph Set WNExternal.OpenAI.Polyhedron
open Path.Homotopic.Quotient (mk_trans mk_symm mk_refl refl_trans trans_refl trans_symm symm_trans
  trans_assoc)
open scoped Topology

noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]
variable {K : AbstractSimplicialComplex V}

local notation "pc" => Path.Homotopic.Quotient.mk

theorem walkPath_append {x y z : V} (p : (baseGraph K).Walk x y) (q : (baseGraph K).Walk y z) :
    pc (walkPath (p.append q)) = (pc (walkPath p)).trans (pc (walkPath q)) := by
  induction p with
  | nil => simp only [Walk.nil_append, walkPath, mk_refl, refl_trans]
  | cons e p ih => simp only [Walk.cons_append, walkPath, mk_trans, ih, trans_assoc]

private theorem walk_between_star_centers {a b : V} {x : Carrier K}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) :
    ∃ w : (baseGraph K).Walk a b,
      pc (walkPath w) = (pc (radialPath ha)).trans (pc (radialPath hb)).symm := by
  by_cases same : a = b
  · subst b
    exact ⟨.nil, by simp only [walkPath, mk_refl, trans_symm]⟩
  · refine ⟨.cons ⟨same, edge_face_of_overlap ha hb⟩ .nil, ?_⟩
    simp only [walkPath, mk_trans, mk_refl, trans_refl]
    rw [← mk_symm, ← mk_trans]
    exact (Path.Homotopic.Quotient.eq.mpr (radial_trans_symm_homotopic_edge ha hb)).symm

private def fromStars {x y : Carrier K} {a b : V} (p : Path x y)
    (ha : x ∈ openStar K a) (hb : y ∈ openStar K b) :
    Path.Homotopic.Quotient (vertex K a) (vertex K b) :=
  ((pc (radialPath ha)).trans (pc p)).trans (pc (radialPath hb)).symm

private theorem walk_of_path_in_star {a b c : V} {x y : Carrier K} {p : Path x y}
    (ha : x ∈ openStar K a) (hb : y ∈ openStar K b)
    (hcx : x ∈ openStar K c) (hcy : y ∈ openStar K c)
    (pathIn : ∀ t, p t ∈ openStar K c) :
    ∃ w : (baseGraph K).Walk a b, pc (walkPath w) = fromStars p ha hb := by
  obtain ⟨first, e₁⟩ := walk_between_star_centers ha hcx
  obtain ⟨last, e₂⟩ := walk_between_star_centers hcy hb
  refine ⟨first.append last, ?_⟩
  have path_eq := Path.Homotopic.Quotient.eq.mpr (path_homotopic_via_star_center hcx hcy pathIn)
  rw [walkPath_append, e₁, e₂, fromStars, path_eq]
  simp only [mk_trans, mk_symm, trans_assoc]

private theorem walk_of_partition {x y : Carrier K} (p : Path x y)
    (t : ℕ → unitInterval) (monotone : Monotone t)
    (cover : ∀ i, ∃ c : V, Set.Icc (t i) (t (i + 1)) ⊆ p ⁻¹' openStar K c)
    (n : ℕ) {a b : V} (ha : p (t 0) ∈ openStar K a) (hb : p (t n) ∈ openStar K b) :
    ∃ w : (baseGraph K).Walk a b, pc (walkPath w) = fromStars (p.subpath (t 0) (t n)) ha hb := by
  induction n generalizing b with
  | zero =>
    simpa only [Path.subpath_self, fromStars, mk_refl, trans_refl]
      using walk_between_star_centers ha hb
  | succ n ih =>
    obtain ⟨c, hs⟩ := cover n
    have le : t n ≤ t (n + 1) := monotone (Nat.le_succ n)
    have left : p (t n) ∈ openStar K c := hs (left_mem_Icc.mpr le)
    have right : p (t (n + 1)) ∈ openStar K c := hs (right_mem_Icc.mpr le)
    have inside (s : unitInterval) : p.subpath (t n) (t (n + 1)) s ∈ openStar K c := by
      have member := mem_range_self (f := p.subpath (t n) (t (n + 1))) s
      rw [Path.range_subpath_of_le p _ _ le] at member
      obtain ⟨u, hu, eq⟩ := member
      rw [← eq]
      exact hs hu
    obtain ⟨first, e₁⟩ := ih left
    obtain ⟨last, e₂⟩ := walk_of_path_in_star left hb left right inside
    refine ⟨first.append last, ?_⟩
    rw [walkPath_append, e₁, e₂, fromStars, fromStars, fromStars,
      ← Path.Homotopic.mk_subpath_trans_mk_subpath p (t 0) (t n) (t (n + 1))]
    simp only [trans_assoc]
    rw [← trans_assoc (pc (radialPath left)).symm _ _, symm_trans, refl_trans]

omit [DecidableEq V] in
private theorem fromStars_cast {x y x' y' : Carrier K} {a b : V} (p : Path x y)
    (hx : x' = x) (hy : y' = y) (ha : x ∈ openStar K a) (hb : y ∈ openStar K b) :
    fromStars (p.cast hx hy) (hx.symm ▸ ha) (hy.symm ▸ hb) = fromStars p ha hb := by
  cases hx
  cases hy
  rfl

omit [DecidableEq V] in
private theorem subpath_cast {x y : Carrier K} (p : Path x y) {r s : unitInterval}
    (hr : r = 0) (hs : s = 1) :
    p.subpath r s = p.cast ((congrArg p hr).trans p.source) ((congrArg p hs).trans p.target) := by
  subst r s
  exact p.subpath_zero_one

/-- Every continuous path between vertices is homotopic relative to its
endpoints to an actual walk in the one-skeleton. -/
theorem exists_homotopic_walkPath {a b : V} (p : Path (vertex K a) (vertex K b)) :
    ∃ w : (baseGraph K).Walk a b, (walkPath w).Homotopic p := by
  obtain ⟨t, first, monotone, ⟨n, last⟩, cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun a : V => (openStar_isOpen K a).preimage p.continuous)
      (fun s _ => by
        obtain ⟨a, ha⟩ := exists_positive K (p s)
        exact Set.mem_iUnion.mpr ⟨a, ha⟩)
  have last' := last n le_rfl
  have start : p (t 0) = vertex K a := (congrArg p first).trans p.source
  have finish : p (t n) = vertex K b := (congrArg p last').trans p.target
  obtain ⟨w, eq⟩ := walk_of_partition p t monotone cover n
    (start.symm ▸ vertex_mem_openStar a) (finish.symm ▸ vertex_mem_openStar b)
  refine ⟨w, Path.Homotopic.Quotient.eq.mp ?_⟩
  rw [eq, subpath_cast p first last',
    fromStars_cast p start finish (vertex_mem_openStar a) (vertex_mem_openStar b), fromStars]
  simp only [radialPath_center, mk_refl, refl_trans]
  rw [show (Path.Homotopic.Quotient.refl (vertex K b)).symm =
    Path.Homotopic.Quotient.refl (vertex K b) from rfl, trans_refl]

/-- The monodromy kernel can be proved trivial by checking just labeled edge loops. -/
theorem injective_of_null_edge_walks {G : Type} [Group G] (v : Voltage K G) (b : V)
    (null : ∀ p : (baseGraph K).Walk b b, walkValue v p = 1 →
      (walkPath p).Homotopic (Path.refl (vertex K b))) :
    Function.Injective (fundamentalGroupToGroup v b) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro γ hγ
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective γ.toPath
  obtain ⟨w, hw⟩ := exists_homotopic_walkPath p
  have wclass : FundamentalGroup.fromPath (pc (walkPath w)) = γ :=
    (Path.Homotopic.Quotient.eq.mpr hw).trans hp
  have value : walkValue v w = 1 := by
    have eq := MonoidHom.mem_ker.mp hγ
    rw [← wclass, fundamentalGroupToGroup_walkPath] at eq
    exact MulOpposite.op_injective eq
  exact Subgroup.mem_bot.mpr (wclass.symm.trans (Path.Homotopic.Quotient.eq.mpr (null w value)))

end

end WellNestedWordProblem.AnnulusSplitting.Presentation
