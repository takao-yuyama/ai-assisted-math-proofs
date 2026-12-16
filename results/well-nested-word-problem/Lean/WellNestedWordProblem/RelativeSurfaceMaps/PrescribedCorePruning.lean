import WellNestedWordProblem.RelativeSurfaceMaps.PrescribedCoreLoops
import WellNestedWordProblem.RelativeSurfaceMaps.LeaflessCore
import WellNestedWordProblem.RelativeSurfaceMaps.FreePairFamily

namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon
variable {V D E : Type} {src dst : E → V} {label : E → D}

private theorem same_leaf_germ (L : Leaf src dst) (u v : Lit E)
    (first : initialEnd src dst u = L.vertex) (second : initialEnd src dst v = L.vertex) :
    u = v := by
  have unique (e : E) (s : Bool) (hit : initialEnd src dst (e, s) = L.vertex) : e = L.edge := by
    by_contra diff
    obtain ⟨noSrc, noDst⟩ := L.other e diff
    cases s
    · exact noDst hit
    · exact noSrc hit
  have different : src L.edge ≠ dst L.edge := by
    intro eq
    rcases L.ends with ⟨l, r⟩ | ⟨l, r⟩
    · exact L.different (r.symm.trans (eq.symm.trans l))
    · exact L.different (l.symm.trans (eq.trans r))
  obtain ⟨e, b⟩ := u
  obtain ⟨k, c⟩ := v
  obtain rfl := unique e b first
  obtain rfl := unique k c second
  cases b <;> cases c
  · rfl
  · exact (different (second.trans first.symm)).elim
  · exact (different (first.trans second.symm)).elim
  · rfl

private theorem reverse_route {u v : V} {w : Word D}
    (r : Route src dst label u v w) : Route src dst label v u (inverted w) := by
  obtain ⟨p, trace, rfl⟩ := r
  refine ⟨inverted p, reverse_trace src dst trace, ?_⟩
  simp [inverted, rename, List.map_reverse, List.map_map, Function.comp_def, WellNestedWordProblem.SurfaceGraph.Polygon.flip]

/-- A nonempty cyclically reduced circuit cannot be based at a leaf. -/
theorem cyclic_route_avoids_leaf (L : Leaf src dst) {u : V} {w : Word D}
    (path : Route src dst label u u w) (nonempty : w ≠ [])
    (cyclic : FreeGroup.IsCyclicallyReduced w) : u ≠ L.vertex := by
  intro h
  subst u
  obtain ⟨first, rest, atFront⟩ := List.exists_cons_of_ne_nil nonempty
  let init := w.dropLast
  let last := w.getLast nonempty
  have atEnd : w = init ++ [last] := (List.dropLast_append_getLast nonempty).symm
  obtain ⟨e, labE, atE, _⟩ := (cons_route src dst label).mp (atFront ▸ path)
  have back := reverse_route path
  rw [atEnd] at back
  change Route src dst label L.vertex L.vertex ((init ++ [last]).reverse.map flip) at back
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons] at back
  obtain ⟨k, labK, atK, _⟩ := (cons_route src dst label).mp back
  have equal : (e, first.2) = (k, (flip last).2) := same_leaf_germ L _ _ atE.symm atK.symm
  have labelEq : last.1 = first.1 :=
    labK.symm.trans ((congrArg label (congrArg Prod.fst equal).symm).trans labE)
  have firstMem : first ∈ w.head? := by rw [atFront]; simp
  have lastMem : last ∈ w.getLast? := by rw [atEnd]; simp
  have sings := cyclic.2 last lastMem first firstMem labelEq
  have opposite : last.2 = !last.2 := sings.trans (congrArg Prod.snd equal)
  cases last.2 <;> simp at opposite

end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.GraphPair.Whitehead
open scoped BigOperators

noncomputable section

variable {I J A E : Type} [DecidableEq E]
variable {target : I → FreeGroup E} {rim : J → FreeGroup A} (f : Hom target rim)
variable (word : I → Word E)

theorem prescribed_core_loops_pruned (M : CoreModel f.hom.range) (L : Leaf M.src M.dst)
    (paths : HasPrescribedCoreLoops f word M)
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i))
    (nonempty : ∀ i, word i ≠ []) :
    HasPrescribedCoreLoops f word (CoreModel.trim M L) := by
  intro j
  obtain ⟨v, placed, path⟩ := paths j
  let w := (List.replicate (f.degree j) (word (f.port j))).flatten
  have cyclic : FreeGroup.IsCyclicallyReduced w := (reduced (f.port j)).flatten_replicate (f.degree j)
  have live : w ≠ [] := by
    intro eq
    have zero := congrArg List.length eq
    have nz := List.length_pos_iff.mpr (nonempty (f.port j))
    simp [w, (f.positive j).ne', nz.ne'] at zero
  have away : v ≠ L.vertex := cyclic_route_avoids_leaf L path live cyclic
  let u := L.project v
  have fixed : u.val = v := by
    classical
    simp [u, Leaf.project, away]
  have stays : Leaf.shift M.label L v = 1 := by
    classical
    simp [Leaf.shift, away]
  have member : FreeGroup.mk w ∈ loops M.src M.dst M.label v := by
    obtain ⟨p, trace, labels⟩ := path
    refine ⟨p, trace, ?_⟩
    change rename M.label p = w at labels
    change value (spelling (l := M.label)) p = FreeGroup.mk w
    calc
      _ = value FreeGroup.of (rename M.label p) := (rename_value ..).symm
      _ = FreeGroup.mk w := by
        rw [labels, WellNestedWordProblem.BassSerre.CyclicVertex.value_eq, mk_eval]
  have lifted : FreeGroup.mk w ∈ loops L.source L.target (M.label ∘ Subtype.val) u := by
    change FreeGroup.mk w ∈ Leaf.paths M.label L (L.project v) (L.project v)
    simpa only [stays, inv_one, one_mul, mul_one] using Leaf.project_path M.label L member
  have exactRoute :=
    reduced_loop _ _ _ (CoreModel.trim M L).folded u (FreeGroup.mk w) lifted
  rw [FreeGroup.toWord_mk, cyclic.isReduced.reduce_eq] at exactRoute
  have site : (CoreModel.trim M L).site u = WellNestedWordProblem.GraphPair.Whitehead.Sheets.atSheet f.hom.range (f.turn j) := by
    change M.site u.val = _
    rwa [fixed]
  exact ⟨u, site, exactRoute⟩

/-- The finite leafless core realizes every specified boundary with
its actual starting sheet and the literal target word. -/
theorem leafless_core_with_prescribed_loops [Finite E] [Fintype A] [Nontrivial A] [Fintype J]
    (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i)) (nonempty : ∀ i, word i ≠ []) :
    ∃ M : CoreModel f.hom.range,
      HasPrescribedCoreLoops f word M ∧
      (∀ v, 2 ≤ degree M.src M.dst v) ∧
      (Nat.card M.E : ℤ) - Nat.card M.V = (Nat.card A : ℤ) - 1 := by
  have existsCore := finite_core_with_prescribed_loops f word reads
  have nontrivial : f.hom.range ≠ ⊥ := by
    intro bottom
    let e : A := Classical.choice inferInstance
    have hit : f.hom (FreeGroup.of e) ∈ f.hom.range := ⟨FreeGroup.of e, rfl⟩
    rw [bottom, Subgroup.mem_bot] at hit
    exact FreeGroup.of_ne_one e (f.faithful (hit.trans (map_one f.hom).symm))
  obtain ⟨M, paths, leafless⟩ := CoreModel.exists_leafless_preserving (HasPrescribedCoreLoops f word)
    existsCore (fun M L h => prescribed_core_loops_pruned f word M L h reduced nonempty) nontrivial
  exact ⟨M, paths, leafless, core_euler f M⟩


/-- Realize an admissible family on finite leafless Schreier cores,
keeping all peripheral phases and the total negative Euler characteristic. -/
theorem FreePairFamily.prescribed_cores [Finite E] (S : FreePairFamily target)
    (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i)) (nonempty : ∀ i, word i ≠ []) :
    ∃ M : (p : S.Parts) → CoreModel (S.map p).hom.range,
      (∀ p, HasPrescribedCoreLoops (S.map p) word (M p)) ∧
      (∀ p v, 2 ≤ degree (M p).src (M p).dst v) ∧
      (∑ p, ((Nat.card (M p).E : ℤ) - Nat.card (M p).V)) = S.defect := by
  have each (p : S.Parts) :=
    letI := S.nontrivialAlphabet p
    leafless_core_with_prescribed_loops (S.map p) word reads reduced nonempty
  choose M marked leafless χ using each
  exact ⟨M, marked, leafless, Finset.sum_congr rfl (fun p _ => χ p)⟩


/-- The visits to a fixed target phase consist of one visit per lap
of each source boundary over its target peripheral. -/
abbrev FreePairFamily.PhaseVisits (S : FreePairFamily target) (i : I) :=
  (q : Ends (fun j : Σ p, S.Boundary p => (S.map j.1).port j.2) i) ×
    Fin ((S.map q.val.1).degree q.val.2)

omit [DecidableEq E] in
theorem FreePairFamily.phase_visit_count (S : FreePairFamily target) (i : I) :
    Nat.card (S.PhaseVisits i) = S.sheets := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (sum_over _ _ _).symm.trans (S.uniform i)

end

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.cyclic_route_avoids_leaf
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.leafless_core_with_prescribed_loops

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.prescribed_cores

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.phase_visit_count
