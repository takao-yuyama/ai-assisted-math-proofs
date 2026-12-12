import Edt0lWordProblem.Definitions
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod

/-! # Splitting a derivation at an actual table boundary -/

namespace Edt0lWordProblem.System
open FreeMonoid
universe u

variable {X : Type u} (s : System X)

abbrev Letter := X ⊕ s.Nonterminal

instance finiteLetter [Finite X] : Finite s.Letter := by
  have := s.finiteNonterminal
  infer_instance

private def applyTables : List s.Table → FreeMonoid s.Letter →* FreeMonoid s.Letter
  | [] => MonoidHom.id _
  | a::ts => (applyTables ts).comp (s.table a)

private lemma applyTables_eq (ts : List s.Table) (w : FreeMonoid s.Letter) :
    s.applyTables ts w = ts.foldl (fun v a => s.table a v) w := by
  induction ts generalizing w with
  | nil => rfl
  | cons a ts ih => exact ih _

private def image {A : Type u} (F : FreeMonoid A →* FreeMonoid A) (a : A) :=
  (F (of a)).toList

private theorem flatMap_image {A : Type u} (F : FreeMonoid A →* FreeMonoid A)
    (w : FreeMonoid A) : w.toList.flatMap (image F) = (F w).toList := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of a => simp [image]
  | mul a b ha hb => simp only [toList_mul, List.flatMap_append, ha, hb, map_mul]

/-- A sentential form after the first t tables. -/
def level (ts : List s.Table) (t : ℕ) : List s.Letter := (s.derive (ts.take t)).toList

/-- Final descendants of each letter under the suffix starting at time t. -/
def future (ts : List s.Table) (t : ℕ) := image (s.applyTables (ts.drop t))

theorem splice (ts us : List s.Table) (t u : ℕ) :
    (s.level ts t).flatMap (s.future us u) =
      (s.derive (ts.take t ++ us.drop u)).toList := by
  unfold level future
  rw [flatMap_image, applyTables_eq, derive, derive, List.foldl_append]

theorem finish (ts : List s.Table) (t : ℕ) :
    (s.level ts t).flatMap (s.future ts t) = (s.derive ts).toList := by
  rw [splice, List.take_append_drop]

theorem future_last (ts : List s.Table) (a : s.Letter) :
    s.future ts ts.length a = [a] := by
  unfold future
  rw [List.drop_length]
  rfl

/-- A finite uniform bound on the number of children, allowing stuttering
steps after the final table. -/
def Bounded (D : ℕ) : Prop :=
  1 ≤ D ∧ ∀ (t : s.Table) (a : s.Letter), (image (s.table t) a).length ≤ D

theorem exists_bound [Finite X] : ∃ D, s.Bounded D := by
  classical
  have := s.finiteTable
  let := Fintype.ofFinite (s.Table × s.Letter)
  let n (x : s.Table × s.Letter) := (image (s.table x.1) x.2).length
  exact ⟨Finset.univ.sup n + 1, by omega,
    fun t a => Nat.le.step (Finset.le_sup (f := n) (Finset.mem_univ (t,a)))⟩

theorem exists_level_succ_eq_flatMap {D : ℕ} (hD : s.Bounded D) (ts : List s.Table) (t : ℕ) :
    ∃ F : s.Letter → List s.Letter, s.level ts (t+1) = (s.level ts t).flatMap F ∧
      ∀ a, (F a).length ≤ D ∧ (F a).flatMap (s.future ts (t+1)) = s.future ts t a := by
  by_cases h : t < ts.length
  · refine ⟨image (s.table ts[t]), ?_, fun a => ⟨hD.2 _ _, ?_⟩⟩
    · unfold level
      rw [List.take_succ_eq_append_getElem h, derive_append_singleton, flatMap_image]
    · unfold future image
      rw [List.drop_eq_getElem_cons h]
      exact flatMap_image _ _
  · have ht : ts.length ≤ t := by omega
    refine ⟨fun a => [a], ?_, ?_⟩
    · unfold level
      rw [List.take_of_length_le ht, List.take_of_length_le (Nat.le.step ht),
        List.flatMap_singleton']
    · intro a
      refine ⟨hD.1, ?_⟩
      unfold future
      rw [List.drop_eq_nil_of_le ht, List.drop_eq_nil_of_le (Nat.le.step ht),
        List.flatMap_singleton]

end Edt0lWordProblem.System
