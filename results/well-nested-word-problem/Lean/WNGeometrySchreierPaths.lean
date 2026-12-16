import WNGeometrySchreierColors
import Mathlib.Combinatorics.SimpleGraph.Ends.Defs

/-! A proper vertex path, allowing pauses, determines a mathlib graph
end. An exterior edge-constant colour distinguishes the sections
represented by two such paths. -/
namespace WellNestedWordProblem.Geometry.Schreier
open Set CategoryTheory
variable {V:Type}

structure ProperPath (D:SimpleGraph V) where
  atV : Nat→V
  step : ∀n,atV n=atV (n+1) ∨ D.Adj (atV n) (atV (n+1))
  escape : ∀F:Finset V,∃N:Nat,∀n,N≤n → atV n∉F

/-- A finite portion of a vertex path that stays outside an obstacle
remains in one component of the complement. -/
theorem componentComplMk_eq_along {D : SimpleGraph V} (F : Finset V) {r : ℕ → V}
    {l k : ℕ} (ordered : l ≤ k)
    (outside : ∀ i, l ≤ i → i ≤ k → r i ∉ F)
    (step : ∀ i, l ≤ i → i < k → r i = r (i+1) ∨ D.Adj (r i) (r (i+1))) :
    D.componentComplMk (outside l le_rfl ordered) = D.componentComplMk (outside k ordered le_rfl) := by
  induction k,ordered using Nat.le_induction with
  | base => rfl
  | succ k lk ih =>
    have preserved := ih (fun i li ik => outside i li (Nat.le_succ_of_le ik))
      (fun i li ik => step i li (Nat.lt_succ_of_lt ik))
    refine preserved.trans ?_
    rcases step k lk (Nat.lt_succ_self k) with eq|adj
    · exact congrArg ((D.induce ((F : Set V)ᶜ)).connectedComponentMk) (Subtype.ext eq)
    · exact D.componentComplMk_eq_of_adj _ _ adj

namespace ProperPath
variable {D:SimpleGraph V}

private noncomputable def start (r:ProperPath D) (F:Finset V) := (r.escape F).choose

private theorem safe (r:ProperPath D) (F:Finset V) {n:Nat} (h:r.start F≤n) : r.atV n∉F := (r.escape F).choose_spec n h

private noncomputable def component (r:ProperPath D) (F:Finset V) : D.ComponentCompl F :=
  D.componentComplMk (r.safe F (le_refl (r.start F)))

private theorem eventually_component (r:ProperPath D) (F:Finset V) {n:Nat} (h:r.start F≤n) :
    r.component F=D.componentComplMk (r.safe F h) := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    refine ih.trans ?_
    rcases r.step n with eq|adj
    · apply congrArg (D.induce ((F:Set V)ᶜ)).connectedComponentMk
      exact Subtype.ext eq
    · exact D.componentComplMk_eq_of_adj _ _ adj

noncomputable def toEnd (r:ProperPath D) : D.end := by
  refine ⟨fun F=>r.component F.unop,?_⟩
  intro F K f
  let n:=max (r.start F.unop) (r.start K.unop)
  have a:=r.eventually_component F.unop (show r.start F.unop≤n from Nat.le_max_left ..)
  have b:=r.eventually_component K.unop (show r.start K.unop≤n from Nat.le_max_right ..)
  change (r.component F.unop).hom (le_of_op_hom f)=r.component K.unop
  rw [a,b]; rfl

/-- Evaluate the end at any point from which the path never meets the
obstacle again. -/
theorem toEnd_component_of_tail (r : ProperPath D) (F : Finset V) (n : ℕ)
    (tail : ∀ i, n ≤ i → r.atV i ∉ F) :
    r.toEnd.val (Opposite.op F) = D.componentComplMk (tail n le_rfl) := by
  let j := max n (r.start F)
  change r.component F = _
  rw [r.eventually_component F (show r.start F ≤ j from le_max_right _ _)]
  exact (componentComplMk_eq_along (D := D) F (r := r.atV) (show n ≤ j from le_max_left _ _)
    (fun i ni _ => tail i ni) (fun i _ _ => r.step i)).symm

theorem ends_differ (r s:ProperPath D) (F:Finset V) (col:V→Prop)
    (edge:∀u∉F,∀v∉F,D.Adj u v → (col u ↔ col v))
    (yes:∃N,∀n,N≤n → col (r.atV n)) (no:∃N,∀n,N≤n → ¬col (s.atV n)) :
    r.toEnd≠s.toEnd := by
  intro eq
  let label := SimpleGraph.ComponentCompl.lift (G:=D) (K:=(F:Set V)) (fun {v} _=>col v)
    (fun {_ _} hu hv adj=>propext (edge _ hu _ hv adj))
  obtain ⟨a,ra⟩ := yes; obtain ⟨b,sb⟩ := no
  let n:=max a (r.start F); let j:=max b (s.start F)
  have labels := congrArg (fun e:D.end=>label (e.val (Opposite.op F))) eq
  change label (r.component F)=label (s.component F) at labels
  rw [r.eventually_component F (show r.start F≤n from Nat.le_max_right ..),
    s.eventually_component F (show s.start F≤j from Nat.le_max_right ..)] at labels
  change col (r.atV n)=col (s.atV j) at labels
  exact sb j (Nat.le_max_left ..) (labels ▸ ra n (Nat.le_max_left ..))

end ProperPath
#print axioms ProperPath.ends_differ
end WellNestedWordProblem.Geometry.Schreier
