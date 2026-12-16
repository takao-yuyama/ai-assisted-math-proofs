import WellNestedWordProblem.FiniteCyclicHierarchy.Placement
import WellNestedWordProblem.FiniteCyclicHierarchy.Corridor
import WellNestedWordProblem.FiniteCyclicHierarchy.LocalResolution
import WellNestedWordProblem.FiniteCyclicHierarchy.TrackTransport

/-! Read the local resolution from the directions of the placed vertices.
The two local endpoints of a crossing component use opposite orientations
of the same target edge. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open SimpleGraph
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (tag)

variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G}
variable (L : Placement P S)

namespace Placement

abbrev Direction (_ : Placement P S) (m : S.V) := {n : S.V // S.graph.Adj m n}

noncomputable def branch (m : S.V) (x : P.V) : Option (L.Direction m) := by
  classical
  exact if h : ∃ d : L.Direction m, (L.route x).forward m d.val then some h.choose else none

theorem branch_eq_some {m : S.V} {x : P.V} {d : L.Direction m} :
    L.branch m x = some d ↔ (L.route x).forward m d.val := by
  classical
  by_cases found : ∃ d : L.Direction m, (L.route x).forward m d.val
  · simp only [branch, dite_eq_left found, Option.some.injEq]
    exact ⟨fun eq => eq ▸ found.choose_spec,
      fun h => Subtype.ext ((L.route x).single found.choose_spec h)⟩
  · simp only [branch, dite_eq_right found, reduceCtorEq, false_iff]
    exact fun h => found ⟨d, h⟩

theorem branch_eq_none {m : S.V} {x : P.V} :
    L.branch m x = none ↔ (L.route x).Sink m := by
  classical
  by_cases found : ∃ d : L.Direction m, (L.route x).forward m d.val
  · simp only [branch, dite_eq_left found, reduceCtorEq, false_iff]
    exact fun h => h _ found.choose_spec
  · simp only [branch, dite_eq_right found, true_iff]
    exact fun y arrow => found ⟨⟨y, (L.route x).adjacent arrow⟩, arrow⟩

theorem distinct_tags_of_between {m : S.V} {x y : P.V} (ne : x ≠ y)
    (between : (L.route x).Between (L.route y) m) :
    tag (L.branch m) x ≠ tag (L.branch m) y := by
  intro eq
  cases hx : L.branch m x with
  | none =>
    cases hy : L.branch m y with
    | none =>
      have same : (Sum.inl x : P.V ⊕ L.Direction m) = Sum.inl y := by
        simpa only [tag, hx, hy, Option.elim_none] using eq
      exact ne (Sum.inl.inj same)
    | some d => simp [tag, hx, hy] at eq
  | some d =>
    cases hy : L.branch m y with
    | none => simp [tag, hx, hy] at eq
    | some d' =>
      have same : (Sum.inr d : P.V ⊕ L.Direction m) = Sum.inr d' := by
        simpa only [tag, hx, hy, Option.elim_some] using eq
      have dirEq := Sum.inr.inj same
      exact between d.val (L.branch_eq_some.mp hx) (dirEq.symm ▸ L.branch_eq_some.mp hy)

abbrev LocalVertex (m : S.V) := Complex.LocalResolution.Vertex P.complex (L.branch m)

noncomputable def localComplex (m : S.V) : Complex (L.LocalVertex m) :=
  Complex.LocalResolution.complex P.complex (L.branch m)

theorem local_exact (m : S.V) : (L.localComplex m).Exact :=
  Complex.LocalResolution.exact_of_source P.complex (L.branch m) P.exactness

noncomputable def edgeColor (e : S.graph.Dart) : P.V → Bool :=
  Complex.LocalResolution.color (L.branch e.fst) ⟨e.snd, e.adj⟩

theorem edgeColor_def (e : S.graph.Dart) (v : P.V) :
    L.edgeColor e v = true ↔ (L.route v).forward e.fst e.snd := by
  unfold edgeColor Complex.LocalResolution.color
  exact (Iff.of_eq (@decide_eq_true_eq _
    (@Option.instDecidableEq (L.Direction e.fst) (fun a b => Classical.propDecidable (a = b)) _ _))).trans
    L.branch_eq_some

theorem opposite_color (e : S.graph.Dart) (v : P.V) :
    L.edgeColor e.symm v = !(L.edgeColor e v) := by
  have forward := (L.route v).opposite e.adj
  have A := L.edgeColor_def e v
  have B := L.edgeColor_def e.symm v
  change L.edgeColor e.symm v = true ↔ (L.route v).forward e.snd e.fst at B
  cases hv : L.edgeColor e v <;> cases hw : L.edgeColor e.symm v <;> simp_all

abbrev Track (e : S.graph.Dart) := P.complex.Track (L.edgeColor e)

noncomputable def sourcePort (e : S.graph.Dart) (p : L.Track e) : L.LocalVertex e.fst :=
  .inr ⟨⟨e.snd, e.adj⟩, p⟩

noncomputable def targetPort (e : S.graph.Dart) (p : L.Track e) : L.LocalVertex e.snd :=
  L.sourcePort e.symm (Complex.flipTrack (L.opposite_color e) p)

theorem exists_median {x y z : P.V} (f : P.complex.face x y z) :
    ∃! m, (L.route x).Median (L.route y) (L.route z) m :=
  (L.route x).unique_median_of_no_common_end (L.route y) (L.route z) S.isTree
    (L.separated_ends x y (P.complex.side f))
    (L.separated_ends y z (P.complex.side (P.complex.rotate f)))
    (L.separated_ends x z (P.complex.side (P.complex.rotate (P.complex.rotate f))).symm)

theorem median_of_distinct_tags {m : S.V} {x y z : P.V}
    (xy : tag (L.branch m) x ≠ tag (L.branch m) y)
    (yz : tag (L.branch m) y ≠ tag (L.branch m) z)
    (zx : tag (L.branch m) z ≠ tag (L.branch m) x) :
    (L.route x).Median (L.route y) (L.route z) m := by
  have excludes {u v : P.V} {d : S.V} (h : tag (L.branch m) u ≠ tag (L.branch m) v)
      (first : (L.route u).forward m d) (second : (L.route v).forward m d) : False := by
    let direction : L.Direction m := ⟨d, (L.route u).adjacent first⟩
    have atU : L.branch m u = some direction := L.branch_eq_some.mpr first
    have atV : L.branch m v = some direction := L.branch_eq_some.mpr second
    exact h (by simp [tag, atU, atV])
  intro d h
  rcases h with ⟨hx, hy⟩ | ⟨hy, hz⟩ | ⟨hz, hx⟩
  · exact excludes xy hx hy
  · exact excludes yz hy hz
  · exact excludes zx hz hx

end Placement
end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Placement.exists_median
