import WNGraphFiniteCuts

/-! Finite cuts can be transferred along graph maps with controlled path
lengths. This includes the insertion of uniformly bounded graph edges and the
comparison of vertex sets when a subdivision introduces new vertices. -/

namespace WellNestedWordProblem.GraphEnds

open SimpleGraph Set

variable {V U : Type} {D : SimpleGraph V} {E : SimpleGraph U}

/-- Vertices joined to the given vertex by a walk of length at most `radius`. -/
def walkBall (D : SimpleGraph V) (center : V) (radius : ℕ) : Set V :=
  {v | ∃ p : D.Walk center v, p.length ≤ radius}

theorem finite_walkBall [D.LocallyFinite] (center : V) (radius : ℕ) :
    (walkBall D center radius).Finite := by
  induction radius generalizing center with
  | zero =>
    apply (Set.finite_singleton center).subset
    rintro v ⟨p,size⟩
    cases p with
    | nil => exact Set.mem_singleton _
    | cons adj rest => simp at size
  | succ n ih =>
    apply ((Set.finite_singleton center).union ((Set.toFinite (D.neighborSet center)).biUnion
      (fun x _ => ih x))).subset
    rintro v ⟨p,size⟩
    cases p with
    | nil => exact Or.inl (Set.mem_singleton _)
    | @cons _ x _ adj rest =>
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨x,adj,rest,Nat.le_of_succ_le_succ size⟩)

/-- A walk joining opposite sides has a crossing edge. Its first endpoint
can be reached by a prefix no longer than the given walk. -/
theorem exists_crossing_prefix {S : Set V} {u v : V} (p : D.Walk u v)
    (different : ¬ (u ∈ S ↔ v ∈ S)) :
    ∃ x ∈ frontier D S, ∃ q : D.Walk u x, q.length ≤ p.length := by
  induction p with
  | nil => exact (different Iff.rfl).elim
  | @cons u w v adj rest ih =>
    by_cases same : u ∈ S ↔ w ∈ S
    · obtain ⟨x,hx,q,le⟩ := ih (fun h => different (same.trans h))
      exact ⟨x,hx,q.cons adj,Nat.succ_le_succ le⟩
    · exact ⟨u,FiniteCut.crossing_mem adj same,.nil,Nat.zero_le _⟩

private theorem near_frontier_of_walk {S : Set V} {u v : V} {r : ℕ}
    (walk : v ∈ walkBall D u r) (different : ¬ (u ∈ S ↔ v ∈ S)) :
    u ∈ ⋃ x ∈ frontier D S, walkBall D x r := by
  obtain ⟨p,le⟩ := walk
  obtain ⟨x,hx,q,small⟩ := exists_crossing_prefix p different
  exact Set.mem_iUnion₂.mpr ⟨x,hx,q.reverse,by simpa only [Walk.length_reverse] using small.trans le⟩

private theorem frontier_compl (S : Set V) : frontier D Sᶜ = frontier D S := by
  classical
  ext u
  change (∃ v, D.Adj u v ∧ ¬ (¬ u ∈ S ↔ ¬ v ∈ S)) ↔
    (∃ v, D.Adj u v ∧ ¬ (u ∈ S ↔ v ∈ S))
  constructor
  · rintro ⟨v,adj,h⟩
    exact ⟨v,adj,fun same => h (not_congr same)⟩
  · rintro ⟨v,adj,h⟩
    exact ⟨v,adj,fun same => h (by simpa only [not_not] using not_congr same)⟩

private theorem infinite_preimage [D.LocallyFinite] {S : Set V}
    (infinite : S.Infinite) (boundary : (frontier D S).Finite) (f : U → V) (M : ℕ)
    (near : ∀ v, ∃ u, v ∈ walkBall D (f u) M) :
    (f ⁻¹' S).Infinite := by
  intro finite
  let B := ⋃ x ∈ frontier D S, walkBall D x M
  have small : B.Finite := boundary.biUnion (fun x _ => finite_walkBall x M)
  have covered : S \ B ⊆ ⋃ x ∈ f '' (f ⁻¹' S), walkBall D x M := by
    rintro v ⟨hv,hvB⟩
    obtain ⟨u,walk⟩ := near v
    have hu : f u ∈ S := by
      by_contra out
      obtain ⟨p,le⟩ := walk
      have back : f u ∈ walkBall D v M :=
        ⟨p.reverse,by simpa only [Walk.length_reverse] using le⟩
      exact hvB (near_frontier_of_walk back (fun same => out (same.mp hv)))
    exact Set.mem_iUnion₂.mpr ⟨f u,⟨u,hu,rfl⟩,walk⟩
  exact (infinite.sdiff small) (((finite.image f).biUnion (fun x _ => finite_walkBall x M)).subset covered)

/-- A proper map that is coarsely onto and maps edges to uniformly bounded
walks pulls a finite separating cut back to a finite separating cut. -/
theorem FiniteCut.preimage_of_bounded_walks [D.LocallyFinite] {S : Set V}
    (cut : FiniteCut D S) (f : U → V) (R M : ℕ)
    (proper : ∀ B : Set V, B.Finite → (f ⁻¹' B).Finite)
    (near : ∀ v, ∃ u, v ∈ walkBall D (f u) M)
    (bounded : ∀ {u v}, E.Adj u v → f v ∈ walkBall D (f u) R) :
    FiniteCut E (f ⁻¹' S) := by
  refine ⟨infinite_preimage cut.leftInfinite cut.finiteFrontier f M near,
    infinite_preimage cut.rightInfinite (frontier_compl S ▸ cut.finiteFrontier) f M near, ?_⟩
  have finite : (⋃ x ∈ frontier D S, walkBall D x R).Finite :=
    cut.finiteFrontier.biUnion (fun x _ => finite_walkBall x R)
  apply (proper _ finite).subset
  rintro u ⟨v,adj,crossing⟩
  exact near_frontier_of_walk (bounded adj) crossing

/-- Add all edges whose endpoints are joined by walks of bounded length. -/
def boundedGraph (D : SimpleGraph V) (R : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ v ∈ walkBall D u R
  symm := ⟨fun _ _ ⟨ne,p,size⟩ =>
    ⟨ne.symm,p.reverse,by simpa only [Walk.length_reverse] using size⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[instance_reducible]
noncomputable def boundedGraphLocallyFinite [D.LocallyFinite] (R : ℕ) :
    (boundedGraph D R).LocallyFinite := fun u =>
  ((finite_walkBall u R).subset (fun _ h => h.2)).fintype

theorem le_boundedGraph {R : ℕ} (positive : 0 < R) : D ≤ boundedGraph D R :=
  fun _ _ adj => ⟨adj.ne,adj.toWalk,positive⟩

theorem finite_cut_boundedGraph_iff [D.LocallyFinite] {R : ℕ} (positive : 0 < R)
    (S : Set V) : FiniteCut (boundedGraph D R) S ↔ FiniteCut D S := by
  constructor
  · intro cut
    exact ⟨cut.leftInfinite,cut.rightInfinite,cut.finiteFrontier.subset (by
      rintro u ⟨v,adj,h⟩
      exact ⟨v,le_boundedGraph positive adj,h⟩)⟩
  · intro cut
    exact cut.preimage_of_bounded_walks id R 0 (fun _ finite => finite)
      (fun v => ⟨v,.nil,le_rfl⟩) (fun adj => adj.2)

theorem nontrivial_end_boundedGraph_iff [D.LocallyFinite] (connected : D.Preconnected)
    {R : ℕ} (positive : 0 < R) : Nontrivial (boundedGraph D R).end ↔ Nontrivial D.end := by
  let _ := boundedGraphLocallyFinite (D := D) R
  have connected' : (boundedGraph D R).Preconnected :=
    fun u v => (connected u v).mono (le_boundedGraph positive)
  exact (nontrivial_end_iff_finite_cut connected').trans
    ((exists_congr (finite_cut_boundedGraph_iff positive)).trans (nontrivial_end_iff_finite_cut connected).symm)

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.preimage_of_bounded_walks
#print axioms WellNestedWordProblem.GraphEnds.nontrivial_end_boundedGraph_iff
