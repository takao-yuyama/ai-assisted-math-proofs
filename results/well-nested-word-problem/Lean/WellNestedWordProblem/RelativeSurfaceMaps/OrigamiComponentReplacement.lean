import WellNestedWordProblem.RelativeSurfaceMaps.ComponentPhaseCount
import WellNestedWordProblem.RelativeSurfaceMaps.RestrictedProjections
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectedRelativeCores
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectedComponentCompetitors
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiReplacementComparison

/-! Replacing one original component can retain every other original
component, including one with cyclic fundamental group. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.SurfaceGraph.Seam
open scoped BigOperators

variable {K I : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem total_sigma (p : ∀ k, J k → I) (d : ∀ k, J k → ℕ) (i : I) :
    total (fun z : Σ k, J k => p z.1 z.2) (fun z => d z.1 z.2) i =
      ∑ k, total (p k) (d k) i := by
  classical
  let e : Ends (fun z : Σ k, J k => p z.1 z.2) i ≃ Σ k, Ends (p k) i :=
    { toFun := fun z => ⟨z.val.1,⟨z.val.2,z.property⟩⟩
      invFun := fun z => ⟨⟨z.1,z.2.val⟩,z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [sum_over]
  calc
    _ = ∑ z : Σ k, Ends (p k) i, d z.1 z.2.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun k _ => (sum_over (p k) (d k) i).symm)

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.RelativeSurfaceMaps.Relative WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open scoped BigOperators

variable {I E : Type} [Fintype I] {w : Multiword I E}
variable (M : Competitor w) (positive : ∀ i, 0 < (w i).length)

private abbrev Part (c : M.Components) := M.graph.connectedPart c

private noncomputable def partPhaseEquiv (t : Tag w) :
    (Σ c : M.Components, {u : (M.Part c).V // t ∈ (M.Part c).used u}) ≃
      {v : M.graph.V // t ∈ M.graph.used v} := by
  let orig := M.graph
  let occupied := {v : orig.V // t ∈ orig.used v}
  let site (v : occupied) := component orig.src orig.dst v.val
  let atComponent (c : M.Components) :
      {u : (M.Part c).V // t ∈ (M.Part c).used u} ≃ {v : occupied // site v = c} := by
    let S : Set orig.V := {v | component orig.src orig.dst v = c}
    let closed := orig.componentClosed c
    exact { toFun := fun u => ⟨⟨u.val.val,orig.restrict_used S closed u.val ▸ u.property⟩,u.val.property⟩
            invFun := fun v => ⟨⟨v.val.val,v.property⟩,
              (orig.restrict_used S closed ⟨v.val.val,v.property⟩).symm ▸ v.val.property⟩
            left_inv u := by rcases u with ⟨⟨a,h⟩,turn⟩; rfl
            right_inv v := by rcases v with ⟨⟨a,turn⟩,h⟩; rfl }
  exact (Equiv.sigmaCongrRight atComponent).trans (Equiv.sigmaFiberEquiv site)

theorem sum_part_phase_counts (t : Tag w) :
    let _ := Fintype.ofFinite M.Components
    (∑ c : M.Components, Nat.card {u : (M.Part c).V // t ∈ (M.Part c).used u}) = M.degree := by
  let _ := Fintype.ofFinite M.Components
  exact Nat.card_sigma.symm.trans ((Nat.card_congr (M.partPhaseEquiv t)).trans (M.uniform t))

open Classical in
private theorem sum_other_add {K B : Type} [Fintype K] [AddCommMonoid B] (f : K → B) (c : K) :
    (∑ r : {r : K // r ≠ c}, f r.val) + f c = ∑ r, f r := by
  let e : {r : K // ¬ r ≠ c} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨c,by simp⟩
      left_inv := fun r => Subtype.ext (not_not.mp r.property).symm
      right_inv := fun _ => rfl }
  have single : (∑ r : {r : K // ¬ r ≠ c}, f r.val) = f c := by
    calc
      _ = ∑ _ : Unit, f c := Fintype.sum_equiv e _ _ (fun r => congrArg f (not_not.mp r.property))
      _ = _ := by simp
  rw [← single]
  exact Fintype.sum_subtype_add_sum_subtype (p := fun r => r ≠ c) f

variable {c : M.Components}
local notation "BasisTarget" => CircuitMarking.basisTarget (M.graph.componentMarking positive c) (M.graph.componentTree c)

/-- Replace precisely one component of the maximum by a relatively
indecomposable family over its marked group. The other components are
copied with all their physical links and visits. -/
theorem realize_component_replacement [Finite E] [DecidableEq E]
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (live : ∀ i, ¬ IsOfFinOrder (FreeGroup.mk (w i)))
    (R : FreePairFamily (BasisTarget)) :
    ∃ C : Competitor w, C.degree = M.degree * R.sheets ∧
      C.graph.eulerDefect =
        (R.sheets : ℤ) * (M.graph.eulerDefect - (M.Part c).eulerDefect) + R.defect := by
  classical
  let _ := Fintype.ofFinite M.Components
  let _ := Fintype.ofFinite (M.Marks positive c)
  let orig := M.graph
  let F := M.componentTreeMap positive c
  let old := M.origami.projection (M.origami.global_of_local M.essential.local_consistency) M.separated
  let scope (q : M.Components) : Set orig.V := {v | component orig.src orig.dst v = q}
  let foldedPart (q : M.Components) := M.middle.selectVisits (old.regionVisits (scope q))
    (old.regionVisits_invariant (scope q) (orig.componentClosed q))
  let oldProjection (q : M.Components) : Projection (M.Part q) (foldedPart q) :=
    old.restrictSource (scope q) (orig.componentClosed q)
  have newPart (p : R.Parts) :=
    let _ := R.nontrivialAlphabet p
    (F.comp (R.map p)).realize_locallyIrreducible (word := w) (fun _ => rfl) live reduced
      (fun i => List.length_pos_iff.mp (positive i)) (R.irreducible p)
  choose H G P folded injective read visited links counts defect using newPart
  let K := (Fin R.sheets × {q : M.Components // q ≠ c}) ⊕ R.Parts
  let A : K → PeripheralGraph w := Sum.elim (fun q => M.Part q.2.val) H
  let B : K → PeripheralGraph w := Sum.elim (fun q => foldedPart q.2.val) G
  let map_ : ∀ x : K, Projection (A x) (B x)
    | .inl q => oldProjection q.2.val
    | .inr p => P p
  let phases (t : Tag w) (q : M.Components) := Nat.card {u : (M.Part q).V // t ∈ (M.Part q).used u}
  have replacementPhases (t : Tag w) :
      (∑ p, Nat.card {v : (H p).V // t ∈ (H p).used v}) = R.sheets * phases t c := by
    rw [show (∑ p, Nat.card {v : (H p).V // t ∈ (H p).used v}) =
      ∑ p, total (F.comp (R.map p)).port (F.comp (R.map p)).degree t.1 from
        Finset.sum_congr rfl (fun p _ => counts p t), ← total_sigma]
    let p (x : Σ k, R.Boundary k) := (R.map x.1).port x.2
    let d (x : Σ k, R.Boundary k) := (R.map x.1).degree x.2
    change total (F.port ∘ p) (fun j => F.degree (p j) * d j) t.1 = _
    rw [total_comp]
    have uniform (j : M.Marks positive c) : total p d j = R.sheets := R.uniform j
    simp_rw [uniform]
    have value := M.component_phase_count positive c t.1 t.2
    change phases t c = total F.port F.degree t.1 at value
    rw [value, sum_over F.port, sum_over F.port, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Nat.mul_comm ..)
  have unionPhases (t : Tag w) : (∑ x : K, Nat.card {v : (A x).V // t ∈ (A x).used v}) =
      M.degree * R.sheets := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (∑ _ : Fin R.sheets, ∑ q : {q : M.Components // q ≠ c}, phases t q.val) +
      (∑ p, Nat.card {v : (H p).V // t ∈ (H p).used v}) = _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [replacementPhases t]
    change R.sheets * (∑ q : {q : M.Components // q ≠ c}, phases t q.val) + R.sheets * phases t c = _
    rw [← Nat.mul_add, sum_other_add (phases t) c, M.sum_part_phase_counts t, Nat.mul_comm]
  have unionFolded (x : K) : Folded (B x).src (B x).dst (B x).label := by
    rcases x with q | p
    · exact M.middle_folded
    · exact folded p
  have unionInjective (x : K) (u : (A x).V) : Function.Injective ((map_ x).loopMap u) := by
    rcases x with q | p
    · exact old.restrictSource_loopMap_injective (scope q.2.val) (orig.componentClosed q.2.val)
        (M.origami.quotient_loopMap_injective M.essential M.separated) u
    · exact injective p u
  have unionRead (x : K) : (A x).EdgesRead := by
    rcases x with q | p
    · exact orig.restrict_edgesRead (scope q.2.val) (orig.componentClosed q.2.val) M.edgesRead
    · exact read p
  have unionVisited (x : K) (u : (A x).V) : ∃ s, (A x).vertex s = u := by
    rcases x with q | p
    · exact orig.restrict_vertices_visited (scope q.2.val) (orig.componentClosed q.2.val) M.visited u
    · exact visited p u
  have unionLinks (x : K) (u : (A x).V) : let L := (A x).localPiece u
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b := by
    rcases x with q | p
    · let v : (M.Part q.2.val).V := u
      let e := (orig.restrictLinkEquiv (scope q.2.val) (orig.componentClosed q.2.val) v).symm
      exact ⟨e.uncut (M.links v.val).1,e.connected (M.links v.val).2⟩
    · exact links p u
  obtain ⟨C,degree,χ⟩ := exists_competitor_of_projected_components map_
    unionFolded unionInjective unionRead unionVisited unionLinks (M.degree * R.sheets)
    (Nat.mul_pos M.positive R.positive) unionPhases
  refine ⟨C,degree,?_⟩
  rw [χ,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ _ : Fin R.sheets, ∑ q : {q : M.Components // q ≠ c}, (M.Part q.val).eulerDefect) +
      ∑ p, (H p).eulerDefect = _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have original : (∑ q : M.Components, (M.Part q).eulerDefect) = orig.eulerDefect := by
    rw [← orig.componentBases_defect]
    apply Finset.sum_congr rfl
    intro q _
    exact (orig.connectedPart q).eulerDefect_eq_basis_rank (orig.componentTree q)
  have others : (∑ q : {q : M.Components // q ≠ c}, (M.Part q.val).eulerDefect) =
      orig.eulerDefect - (M.Part c).eulerDefect := by
    exact eq_sub_iff_add_eq.mpr ((sum_other_add (fun q => (M.Part q).eulerDefect) c).trans original)
  rw [others]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun p _ => defect p))

/-- No relatively indecomposable replacement of a single component
of the essential-origami maximizer strictly improves its Euler defect
per sheet. -/
theorem bound_component_replacement [Finite E] [DecidableEq E]
    (maximal : ∀ N : Competitor w, (N.graph.eulerDefect : ℚ) / N.degree ≤
      (M.graph.eulerDefect : ℚ) / M.degree)
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (live : ∀ i, ¬ IsOfFinOrder (FreeGroup.mk (w i)))
    (R : FreePairFamily (BasisTarget)) :
    R.defect ≤ (R.sheets : ℤ) * (M.Part c).eulerDefect := by
  obtain ⟨C,degree,defect⟩ := M.realize_component_replacement positive reduced live R
  have bound := maximal C
  rw [degree,defect] at bound
  have old : (0 : ℚ) < M.degree := by exact_mod_cast M.positive
  have scaled : (0 : ℚ) < ↑(M.degree * R.sheets) := by exact_mod_cast Nat.mul_pos M.positive R.positive
  have product := (div_le_div_iff₀ scaled old).mp bound
  have ratio : ((R.sheets : ℚ) * ((M.graph.eulerDefect : ℚ) - (M.Part c).eulerDefect) + R.defect) * M.degree ≤
      ((R.sheets : ℚ) * (M.graph.eulerDefect : ℚ)) * M.degree := by
    push_cast at product
    simpa only [mul_left_comm,mul_assoc,mul_comm] using product
  have small := (mul_le_mul_iff_of_pos_right old).mp ratio
  have ans : (R.defect : ℚ) ≤ (R.sheets : ℚ) * (M.Part c).eulerDefect := by linarith only [small]
  exact_mod_cast ans

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.sum_part_phase_counts
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.realize_component_replacement
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.bound_component_replacement
