import WNGraphControlledCuts
import WNGeometrySchreierEnds

/-! Finite separating cuts and nontrivial almost invariant subsets of the
right coset space of a cyclic subgroup. -/

namespace WellNestedWordProblem.Geometry.Schreier

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.GraphEnds
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}

private def translate (a k : G) : Vertex a → Vertex a :=
  Quotient.lift (fun x => vertex a (x * k)) fun x y rel => by
    obtain ⟨n,hn⟩ := (same_coset a x y).mp (Quotient.sound rel)
    exact (same_coset a _ _).mpr ⟨n, by rw [hn,mul_assoc]⟩

private theorem translate_translate (a k l : G) (v : Vertex a) :
    translate a l (translate a k v) = translate a (k * l) v := by
  induction v using Quotient.inductionOn with
  | _ x =>
    change vertex a ((x * k) * l) = vertex a (x * (k * l))
    rw [mul_assoc]

private theorem translate_one (a : G) (v : Vertex a) : translate a 1 v = v := by
  induction v using Quotient.inductionOn with
  | _ x =>
    change vertex a (x * 1) = vertex a x
    rw [mul_one]

/-- Right multiplication on the right cosets `⟨a⟩ x`. -/
def rightTranslate (a k : G) : Equiv.Perm (Vertex a) where
  toFun := translate a k
  invFun := translate a k⁻¹
  left_inv v := by rw [translate_translate,mul_inv_cancel,translate_one]
  right_inv v := by rw [translate_translate,inv_mul_cancel,translate_one]

@[simp] theorem rightTranslate_vertex (a k x : G) :
    rightTranslate a k (vertex a x) = vertex a (x * k) := rfl

theorem rightTranslate_mul (a k l : G) (v : Vertex a) :
    rightTranslate a (k * l) v = rightTranslate a l (rightTranslate a k v) :=
  (translate_translate a k l v).symm

theorem rightTranslate_one (a : G) (v : Vertex a) : rightTranslate a 1 v = v :=
  translate_one a v

/-- Reading one letter either moves along a Schreier edge or stays
at the same coset. -/
theorem step_or_eq (m : Marking ev) (a : G) (v : Vertex a) (t : T) :
    v = rightTranslate a (ev t) v ∨ (graph m a).Adj v (rightTranslate a (ev t) v) := by
  induction v using Quotient.inductionOn with
  | _ x =>
    change vertex a x = vertex a (x * ev t) ∨ (graph m a).Adj (vertex a x) (vertex a (x * ev t))
    by_cases equal : vertex a x = vertex a (x * ev t)
    · exact Or.inl equal
    · exact Or.inr ⟨equal,x,x * ev t,rfl,rfl,t,rfl⟩

theorem adj_translate (m : Marking ev) (a : G) {u v : Vertex a}
    (edge : (graph m a).Adj u v) : ∃ t, rightTranslate a (ev t) u = v := by
  obtain ⟨_,x,y,hx,hy,t,eq⟩ := edge
  change y = x * ev t at eq
  exact ⟨t,by rw [← hx,← hy,eq,rightTranslate_vertex]⟩

private theorem finite_letters (m : Marking ev) : Finite T := by
  classical
  exact Set.finite_univ_iff.mp (m.letters.finite_toSet.subset (fun t _ => m.all t))

@[instance_reducible]
noncomputable def graphLocallyFinite (m : Marking ev) (a : G) : (graph m a).LocallyFinite := by
  intro u
  let _ : Finite T := finite_letters m
  have finite : ((graph m a).neighborSet u).Finite :=
    (Set.finite_range (fun t : T => rightTranslate a (ev t) u)).subset
      (fun _ h => adj_translate m a h)
  exact finite.fintype

theorem walk_of_word (m : Marking ev) (a : G) (w : List T) (v : Vertex a) :
    rightTranslate a (read ev w) v ∈ walkBall (graph m a) v w.length := by
  induction w generalizing v with
  | nil =>
    change rightTranslate a 1 v ∈ walkBall (graph m a) v 0
    rw [rightTranslate_one]
    exact ⟨.nil,le_rfl⟩
  | cons t w ih =>
    change rightTranslate a (ev t * read ev w) v ∈ walkBall (graph m a) v (w.length + 1)
    rw [rightTranslate_mul]
    rcases step_or_eq m a v t with same | adj
    · rw [← same]
      obtain ⟨p,le⟩ := ih v
      exact ⟨p,le.trans (Nat.le_succ _)⟩
    · obtain ⟨p,le⟩ := ih (rightTranslate a (ev t) v)
      exact ⟨p.cons adj,Nat.succ_le_succ le⟩

theorem graph_preconnected (m : Marking ev) (a : G) : (graph m a).Preconnected := by
  have reaches (v : Vertex a) : (graph m a).Reachable (vertex a 1) v := by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep v
    change (graph m a).Reachable (vertex a 1) (vertex a x)
    obtain ⟨w,hw⟩ := m.generates x
    obtain ⟨p,_⟩ := walk_of_word m a w (vertex a 1)
    rw [hw,rightTranslate_vertex,one_mul] at p
    exact ⟨p⟩
  exact fun u v => (reaches u).symm.trans (reaches v)

private theorem word_of_walk (m : Marking ev) (a : G) {u v : Vertex a} (p : (graph m a).Walk u v) :
    ∃ w : List T, w.length = p.length ∧ rightTranslate a (read ev w) u = v := by
  induction p with
  | nil => exact ⟨[],rfl,rightTranslate_one a _⟩
  | @cons u x v edge tail ih =>
    obtain ⟨s,move⟩ := adj_translate m a edge
    obtain ⟨w,length,arrive⟩ := ih
    refine ⟨s :: w,congrArg Nat.succ length,?_⟩
    change rightTranslate a (ev s * read ev w) u = v
    rw [rightTranslate_mul,move,arrive]

/-- In the bounded thickening, an edge represents a move by a marking word
whose length is at most the prescribed bound. -/
theorem bounded_adjacency_iff (m : Marking ev) (a : G) (radius : ℕ) {u v : Vertex a} :
    (boundedGraph (graph m a) radius).Adj u v ↔
      u ≠ v ∧ ∃ w : List T, w.length ≤ radius ∧ rightTranslate a (read ev w) u = v := by
  constructor
  · rintro ⟨ne,p,small⟩
    obtain ⟨w,length,move⟩ := word_of_walk m a p
    exact ⟨ne,w,length.le.trans small,move⟩
  · rintro ⟨ne,w,small,rfl⟩
    obtain ⟨p,length⟩ := walk_of_word m a w u
    exact ⟨ne,p,length.trans small⟩

/-- The symmetric difference with the preimage under right multiplication. -/
def discrepancy (a : G) (S : Set (Vertex a)) (k : G) : Set (Vertex a) :=
  {v | ¬ (v ∈ S ↔ rightTranslate a k v ∈ S)}

/-- Nontriviality is measured on the coset space, where both sides must be
infinite. Almost invariance means finite symmetric differences on that space. -/
structure NontrivialAlmostInvariant (a : G) (S : Set (Vertex a)) : Prop where
  leftInfinite : S.Infinite
  rightInfinite : Sᶜ.Infinite
  finiteDiscrepancy : ∀ k, (discrepancy a S k).Finite

private theorem discrepancy_mul_subset (a : G) (S : Set (Vertex a)) (k l : G) :
    discrepancy a S (k * l) ⊆ discrepancy a S k ∪ (rightTranslate a k) ⁻¹' discrepancy a S l := by
  intro v different
  by_contra same
  have first : v ∈ S ↔ rightTranslate a k v ∈ S :=
    not_not.mp (fun h => same (Or.inl h))
  have second : rightTranslate a k v ∈ S ↔ rightTranslate a l (rightTranslate a k v) ∈ S := by
    exact not_not.mp (fun h => same (Or.inr h))
  exact different ((rightTranslate_mul a k l v).symm ▸ first.trans second)

theorem finite_cut_iff_almost_invariant (m : Marking ev) (a : G) (S : Set (Vertex a)) :
    FiniteCut (graph m a) S ↔ NontrivialAlmostInvariant a S := by
  constructor
  · intro cut
    have letters (t : T) : (discrepancy a S (ev t)).Finite := by
      apply cut.finiteFrontier.subset
      intro v different
      rcases step_or_eq m a v t with eq | edge
      · exact (different (eq ▸ Iff.rfl)).elim
      · exact FiniteCut.crossing_mem edge different
    refine ⟨cut.leftInfinite,cut.rightInfinite,fun k => ?_⟩
    obtain ⟨w,rfl⟩ := m.generates k
    induction w with
    | nil =>
      change (discrepancy a S 1).Finite
      simpa only [discrepancy,rightTranslate_one,iff_self,not_true_eq_false,Set.ofPred_false]
        using (Set.finite_empty : (∅ : Set (Vertex a)).Finite)
    | cons t w ih =>
      change (discrepancy a S (ev t * read ev w)).Finite
      refine ((letters t).union (ih.preimage (rightTranslate a (ev t)).injective.injOn)).subset ?_
      exact discrepancy_mul_subset a S _ _
  · intro almost
    let _ : Finite T := finite_letters m
    refine ⟨almost.leftInfinite,almost.rightInfinite,?_⟩
    apply (Set.finite_iUnion (fun t : T => almost.finiteDiscrepancy (ev t))).subset
    rintro u ⟨v,edge,different⟩
    obtain ⟨t,rfl⟩ := adj_translate m a edge
    exact Set.mem_iUnion.mpr ⟨t,different⟩

theorem nontrivial_end_iff_almost_invariant (m : Marking ev) (a : G) :
    Nontrivial (graph m a).end ↔ ∃ S, NontrivialAlmostInvariant a S := by
  let _ := graphLocallyFinite m a
  exact (nontrivial_end_iff_finite_cut (graph_preconnected m a)).trans
    (exists_congr (finite_cut_iff_almost_invariant m a))

/-- The vertex quotient describing relative ends is independent of the
marking used for the Schreier edges. -/
theorem nontrivial_end_change_marking {U : Type} {value : U → G}
    (m : Marking ev) (m' : Marking value) (a : G) :
    Nontrivial (graph m a).end ↔ Nontrivial (graph m' a).end :=
  (nontrivial_end_iff_almost_invariant m a).trans (nontrivial_end_iff_almost_invariant m' a).symm

end WellNestedWordProblem.Geometry.Schreier

#print axioms WellNestedWordProblem.Geometry.Schreier.nontrivial_end_iff_almost_invariant
#print axioms WellNestedWordProblem.Geometry.Schreier.nontrivial_end_change_marking
#print axioms WellNestedWordProblem.Geometry.Schreier.bounded_adjacency_iff
