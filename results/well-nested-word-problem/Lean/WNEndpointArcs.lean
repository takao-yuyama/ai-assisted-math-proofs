import WNEndpointMatching
import WNGeometryBottleneck
import GrammarDifferences
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin

/-! The metric and marked-word conclusions of the endpoint matching in §§7–8.
All marks and group positions in the final theorem are taken on the *same*
spelled word. The input concerning interpolation is the factor expression at
endpoints and the metric bound coming from shared factors. -/
namespace WellNestedWordProblem.EndpointArcs

open WellNestedWordProblem.EndpointMatching WellNestedWordProblem.Geometry
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)

variable {I V B : Type}

inductive Touch (s t : I → V) (dir : V → V → B) (x : V) : I → B → Prop
  | start (i) (hs : s i = x) (ht : t i ≠ x) : Touch s t dir x i (dir x (t i))
  | finish (i) (hs : s i ≠ x) (ht : t i = x) : Touch s t dir x i (dir x (s i))
  | enter (i) (hs : s i ≠ x) (ht : t i ≠ x) (ne : dir x (s i) ≠ dir x (t i)) :
      Touch s t dir x i (dir x (s i))
  | leave (i) (hs : s i ≠ x) (ht : t i ≠ x) (ne : dir x (s i) ≠ dir x (t i)) :
      Touch s t dir x i (dir x (t i))

def segmentGraph (s t : I → V) (dir : V → V → B) (x : V) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ b, Touch s t dir x i b ∧ Touch s t dir x j b
  symm := ⟨by rintro i j ⟨hne,b,hi,hj⟩; exact ⟨hne.symm,b,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem shared {s t : I → V} {dir : V → V → B} {x : V}
    {b : B} {i j : I} (hi : Touch s t dir x i b) (hj : Touch s t dir x j b) :
    (segmentGraph s t dir x).Reachable i j := by
  by_cases e : i = j
  · exact e ▸ SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (show (segmentGraph s t dir x).Adj i j from ⟨e,b,hi,hj⟩)

private theorem reachable_of_turns {s t : I → V} {dir : V → V → B} {x : V} {b c : B}
    {i j : I} (hi : Touch s t dir x i b) (hj : Touch s t dir x j c)
    (turns : Relation.EqvGen (Turn s t dir x) b c) : (segmentGraph s t dir x).Reachable i j := by
  let Can (q : B) := ∃ l, Touch s t dir x l q ∧ (segmentGraph s t dir x).Reachable i l
  have step (q r : B) (l : I) (hq : Touch s t dir x l q) (hr : Touch s t dir x l r) :
      Can q → Can r := by
    rintro ⟨v,hv,reach⟩
    exact ⟨l,hr,reach.trans (shared hv hq)⟩
  have eq : Can b ↔ Can c := by
    clear hi hj
    induction turns with
    | rel q r a =>
      cases a with
      | cross l hs ht ne =>
        have u := Touch.enter l hs ht ne
        have v := Touch.leave l hs ht ne
        exact ⟨step _ _ l u v,step _ _ l v u⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  obtain ⟨l,hl,reach⟩ := eq.mp ⟨i,hi,.rfl⟩
  exact reach.trans (shared hl hj)

/-- Finitely many segments suffice to bound the number of shared-factor moves,
regardless of the word length and the valencies of the tree. -/
theorem short_matching [Fintype I] (s t : I → V) (next : I ≃ I)
    (cyc : ∀ i, t i = s (next i)) (dir : V → V → B) :
    ∃ perm : I ≃ I, ∀ i, s i = t (perm i) ∧
      ∃ p : (segmentGraph s t dir (s i)).Walk i (perm i), p.length < Fintype.card I := by
  obtain ⟨perm,hp⟩ := match_endpoints s t next cyc dir
  refine ⟨perm,fun i => ⟨(hp i).1,?_⟩⟩
  have reach : (segmentGraph s t dir (s i)).Reachable i (perm i) := by
    by_cases e : s i = t i
    · rw [(hp i).2.1 e]
    · have ne : s (perm i) ≠ s i := by
        intro h
        have eq : s (perm i) = t (perm i) := h.trans (hp i).1
        have fix := perm.injective ((hp (perm i)).2.1 eq)
        exact e (by simpa [fix] using eq)
      exact reachable_of_turns (.start i rfl (Ne.symm e)) (.finish _ ne (hp i).1.symm) ((hp i).2.2 e)
  obtain ⟨p,hp⟩ := reach.exists_isPath
  exact ⟨p,hp.length_lt⟩

private theorem walk_bound {J G : Type} (D : Distance G) (vals : J → G) (K : Nat)
    (graph : SimpleGraph J) (near : ∀ i j, graph.Adj i j → D.d (vals i) (vals j) ≤ K)
    {a b : J} (p : graph.Walk a b) : D.d (vals a) (vals b) ≤ p.length*K := by
  induction p with
  | nil => simp [D.refl]
  | @cons a b c edge rest ih =>
    calc D.d (vals a) (vals c) ≤ D.d (vals a) (vals b) + D.d (vals b) (vals c) := D.triangle ..
      _ ≤ K + rest.length * K := Nat.add_le_add (near _ _ edge) ih
      _ = _ := by simp [Nat.add_mul,Nat.add_comm]

def height (marks : List Bool) (n : Nat) : Nat := (marks.take n).count true
def intervalMass (marks : List Bool) (lo hi : Nat) : Nat :=
  ((marks.drop lo).take (hi-lo)).count true

theorem interval_difference (marks : List Bool) {lo hi : Nat} (ordered : lo ≤ hi) :
    (intervalMass marks lo hi : Int) = (height marks hi : Int) - height marks lo := by
  have e : marks.take hi = marks.take lo ++ (marks.drop lo).take (hi-lo) := by
    rw [←List.take_add,Nat.add_sub_of_le ordered]
  have counts := congrArg (List.count true) e
  simp only [List.count_append] at counts
  unfold intervalMass height
  omega

variable {G T : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one

/-- Group vertex and height at a literal position of the underlying loop. -/
def visit (ev : T → G) (base : G) (word : List T) (marks : List Bool) (p : Nat) : G × Nat :=
  (base ⋆ read ev (word.take p),height marks p)

/-- For the given red intervals in a visibly marked word, produce exactly the
signed arc witness required for this node in WNGeometry.MarkedPolygonLaw.
Consecutive blue segments may include the wrap through the root of the word;
no red interval crosses the root, so the winding integer may be taken to be zero. -/
theorem marked_word_arcs {r : Nat} (D : Distance G)
    (left : ∀ g x y, D.d (g ⋆ x) (g ⋆ y) = D.d x y)
    (ev : T → G) (base : G) (word : List T) (marks : List Bool)
    (A : G × Nat → Prop) (visited : ∀ p ≤ word.length, A (visit ev base word marks p))
    (lo hi : Fin r → Nat) (ordered : ∀ i, lo i ≤ hi i) (bounded : ∀ i, hi i ≤ word.length)
    (s t : Fin r → V) (next : Fin r ≃ Fin r) (cyclic : ∀ i, t i = s (next i))
    (dir : V → V → B) (evVertex : V → G) (g c : Fin r → G)
    (blueStart : ∀ i, (visit ev base word marks (hi i)).1 = evVertex (s i) ⋆ g i)
    (blueEnd : ∀ i, (visit ev base word marks (lo (next i))).1 = evVertex (t i) ⋆ (g i ⋆ c i))
    (K C : Nat) (boundedConst : ∀ i, D.d 𝟙 (c i) ≤ C)
    (close : ∀ x i j b, Touch s t dir x i b → Touch s t dir x j b → D.d (g i) (g j) ≤ K) :
    ∃ arcs : List ((G × Nat) × (G × Nat)),
      arcs.length = r ∧
      (∀ e ∈ arcs, A e.1 ∧ A e.2 ∧ D.d e.1.1 e.2.1 ≤ (r-1)*K+C) ∧
      (∑ i, (intervalMass marks (lo i) (hi i) : Int)) = (arcs.map displacement).sum := by
  classical
  obtain ⟨p,matching⟩ := short_matching s t next cyclic dir
  let v := visit ev base word marks
  let arc (i : Fin r) := (v (hi i),v (lo (next (p i))))
  refine ⟨List.ofFn arc,by simp,?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    refine ⟨visited _ (bounded i),visited _ ((ordered _).trans (bounded _)),?_⟩
    obtain ⟨vertex,path,length⟩ := matching i
    have small := walk_bound D g K _ (fun u v e => by
      obtain ⟨_,b,hu,hv⟩ := e
      exact close _ u v b hu hv) path
    have upper : path.length ≤ r-1 := by
      rw [Fintype.card_fin] at length
      omega
    have cNear : D.d (g (p i)) (g (p i) ⋆ c (p i)) ≤ C := by
      have e := left (g (p i)) 𝟙 (c (p i))
      rw [GroupLaw.mul_one] at e
      exact e ▸ boundedConst (p i)
    change D.d (visit ev base word marks (hi i)).1 (visit ev base word marks (lo (next (p i)))).1 ≤ _
    rw [blueStart,blueEnd,←vertex,left]
    exact (D.triangle _ _ _).trans (Nat.add_le_add (small.trans (Nat.mul_le_mul_right K upper)) cNear)
  · rw [List.map_ofFn,List.sum_ofFn]
    change (∑ i, (intervalMass marks (lo i) (hi i) : Int)) =
      ∑ i, ((height marks (hi i) : Int) - height marks (lo (next (p i))))
    simp_rw [interval_difference marks (ordered _)]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    have e := (p.trans next).sum_comp (fun i => (height marks (lo i) : Int))
    exact congrArg _ e.symm

#print axioms marked_word_arcs

end WellNestedWordProblem.EndpointArcs
