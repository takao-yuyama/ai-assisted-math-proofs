import WNPlaneBigPowers

/-! A uniform threshold for arbitrary signed exponents of a fixed
reduced list, obtained over all sign assignments. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open WellNestedWordProblem.PowerRays (separated product)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

private def orient (a : G) (negative : Bool) : G := if negative then a⁻¹ else a
private theorem line (a : G) (b : Bool) : Related (orient a b) a := by
  cases b with | false => exact MullerSchupp.ParentCosets.related_refl _ | true => exact inverse_line _
private theorem infinite_orient {a : G} (live : InfiniteOrder a) (b : Bool) : InfiniteOrder (orient a b) := by
  cases b with | false => exact live | true => exact infinite_inverse live

private theorem product_eq {I : Type} (a : I→G) (x : I→ℕ) (w : List I) :
    product a x w=(w.map (fun i => a i ^ x i)).prod := by
  induction w with
  | nil => rfl
  | cons i w ih => change MullerSchupp.ParentCosets.pow (a i) (x i)*product a x w=_; rw [natPow_project,ih]; rfl

theorem signed_big_powers_of_torsion (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) {n : ℕ} (a : Fin n→G) (pos : 0<n)
    (apart : separated ((List.finRange n).map a)) (inf : ∀i,InfiniteOrder (a i)) :
    ∃ B : ℕ,∀ x : Fin n→ℤ,(∀i,B<(x i).natAbs)→
      ((List.finRange n).map (fun i => a i ^ x i)).prod≠1 := by
  classical
  let b (s : Fin n→Bool) (i : Fin n) := orient (a i) (s i)
  have red (s : Fin n→Bool) : separated ((List.finRange n).map (b s)) := by
    apply (sep_chain _).mpr
    apply (List.isChain_map _).mpr
    have h := (List.isChain_map _).mp ((sep_chain _).mp apart)
    exact h.imp (fun {i j} no e => no (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (line _ _))
      (MullerSchupp.ParentCosets.related_trans e (line _ _))))
  choose bound good using fun s => big_powers_of_torsion tf m wp (b s) pos (red s) (fun i => infinite_orient (inf i) _)
  let B := Finset.univ.sup bound
  refine ⟨B,fun x above => ?_⟩
  let s (i : Fin n) := decide (x i<0)
  have all (i : Fin n) : bound s < (x i).natAbs :=
    lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ s)) (above i)
  have h := good s (fun i => (x i).natAbs) all
  rw [product_eq] at h
  have signPow (g : G) (z : ℤ) : (orient g (decide (z<0)))^z.natAbs=g^z := by
    cases z with
    | ofNat n => simp [orient]
    | negSucc n => simp [orient,zpow_negSucc,inv_pow]
  simpa only [b,s,signPow] using h

#print axioms signed_big_powers_of_torsion
end WNPlane.ShortCoset
