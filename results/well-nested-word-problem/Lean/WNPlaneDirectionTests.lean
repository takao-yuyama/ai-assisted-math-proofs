import WNPlaneNormalPower
import WNPowerInequations
import WNPlaneAxisNormalization

/-! Once two directions differ, conjugating them by powers of two
prescribed elements preserves their difference on all sufficiently
large multiples of a positive integer. -/
namespace WNPlane.MapDirections
open MullerSchupp.ParentCosets (Related InfiniteOrder conj E)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.IntegralPowerEquations WellNestedWordProblem.PathEquations WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

theorem raw_conj (a b : G) : conj a b=a*b*a⁻¹ := rfl

theorem relative (a b h k : G) : Related (conj h a) (conj k b) ↔ Related a (conj (h⁻¹*k) b) := by
  constructor
  · intro r; have t := MullerSchupp.ParentCosets.related_conj h⁻¹ r
    have first : conj h⁻¹ (conj h a)=a := by simp [raw_conj,mul_assoc]
    have second : conj h⁻¹ (conj k b)=conj (h⁻¹*k) b := (MullerSchupp.ParentCosets.conj_comp _ _ _).symm
    simpa only [first,second] using t
  · intro r; have t := MullerSchupp.ParentCosets.related_conj h r
    have same : conj h (conj (h⁻¹*k) b)=conj k b := by simp [raw_conj,mul_assoc]
    simpa only [same] using t

theorem transporter_tests {ev:T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (a b k : G) (inf : InfiniteOrder a) (krel : Related a (conj k b)) :
    ∃A B : G,∀h:G,Related a (conj h b) ↔ conj h B=A ∨ conj h B=A⁻¹ := by
  obtain ⟨M,pos,normalizes⟩ := normal_power_mathlib m wp a inf
  let A := a^M
  let B := conj k⁻¹ A
  have ksame (h:G) : conj h B=conj (h*k⁻¹) A := (MullerSchupp.ParentCosets.conj_comp _ _ _).symm
  have turn (h:G) : conj (h*k⁻¹) (conj k b)=conj h b := by simp [raw_conj,mul_assoc]
  refine ⟨A,B,fun h => ?_⟩
  rw [ksame]
  constructor
  · intro r
    have t := MullerSchupp.ParentCosets.related_conj (h*k⁻¹) krel
    rw [turn] at t
    have st := normalizes _ (MullerSchupp.ParentCosets.related_trans r (MullerSchupp.ParentCosets.related_symm t))
    rw [natPow_project] at st
    exact st
  · intro sign
    have fixed : E a (h*k⁻¹) := by
      refine MullerSchupp.ParentCosets.related_symm ⟨M,M,pos,pos,?_⟩
      rw [←MullerSchupp.ParentCosets.conj_pow,natPow_project]
      exact sign
    have t := MullerSchupp.ParentCosets.related_conj (h*k⁻¹) krel
    rw [turn] at t
    exact MullerSchupp.ParentCosets.related_trans fixed t

structure Test (G : Type) where
  left : G
  right : G
  leftMover : G
  rightMover : G

def Test.good (t : Test G) (n : ℕ) := ¬Related (conj (t.leftMover^n) t.left) (conj (t.rightMover^n) t.right)

private def expr (u v A B : G) : Expr G G :=
  let h : Expr G G := .mul (.inv (.var u)) (.var v)
  .mul (.mul (.mul h (.const B)) (.inv h)) (.const A⁻¹)

private theorem equation (u v A B : G) (n : ℕ) :
    value (expr u v A B) n=1 ↔ conj ((u^n)⁻¹*v^n) B=A := by
  change (((u^(n:ℤ))⁻¹*v^(n:ℤ))*B*((u^(n:ℤ))⁻¹*v^(n:ℤ))⁻¹)*A⁻¹=1 ↔ _
  simp [raw_conj,mul_inv_eq_one]

theorem preserve_one (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (t : Test G) (live : InfiniteOrder t.left)
    (zero : t.good 0) : ∃ d:ℕ,0<d ∧ ∃K:ℕ,∀n:ℕ,K≤n→t.good (d*n) := by
  classical
  by_cases moves : ∃k,Related t.left (conj k t.right)
  · obtain ⟨k,rk⟩ := moves
    obtain ⟨A,B,test⟩ := transporter_tests m wp _ _ k live rk
    let eqn (c:G) := expr t.leftMover t.rightMover c B
    have iff_ (n : ℕ) : t.good n ↔ value (eqn A) n≠1 ∧ value (eqn A⁻¹) n≠1 := by
      simp only [Test.good,relative,test,not_or]
      exact and_congr (not_congr (equation _ _ A B n)).symm (not_congr (equation _ _ A⁻¹ B n)).symm
    have pres := WellNestedWordProblem.PowerInequations.simultaneous tf m wp [eqn A,eqn A⁻¹] (by
      intro p hp; rcases List.mem_cons.mp hp with rfl|hp
      · exact ((iff_ 0).mp zero).1
      · obtain rfl := List.mem_singleton.mp hp; exact ((iff_ 0).mp zero).2)
    obtain ⟨d,pos,K,h⟩ := pres
    exact ⟨d,pos,K,fun n hn => (iff_ _).mpr ⟨h n hn _ (by simp),h n hn _ (by simp)⟩⟩
  · exact ⟨1,by decide,0,fun n _ rel => moves ⟨_,(relative _ _ _ _).mp rel⟩⟩

theorem preserve (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (ts : List (Test G)) (live : ∀t∈ts,InfiniteOrder t.left)
    (zero : ∀t∈ts,t.good 0) : ∃d:ℕ,0<d ∧ ∃K:ℕ,∀n:ℕ,K≤n→∀t∈ts,t.good (d*n) := by
  classical
  induction ts with
  | nil => exact ⟨1,by decide,0,by simp⟩
  | cons t ts ih =>
    obtain ⟨a,ha,K,first⟩ := preserve_one tf m wp t (live t (by simp)) (zero t (by simp))
    obtain ⟨b,hb,M,back⟩ := ih (fun p hp => live p (by simp [hp])) (fun p hp => zero p (by simp [hp]))
    refine ⟨a*b,Nat.mul_pos ha hb,max K M,?_⟩
    intro n hn p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · simpa only [Nat.mul_assoc] using first (b*n) ((le_max_left _ _).trans (hn.trans (Nat.le_mul_of_pos_left _ hb)))
    · simpa only [←Nat.mul_assoc,Nat.mul_comm b a] using back (a*n) ((le_max_right _ _).trans (hn.trans (Nat.le_mul_of_pos_left _ ha))) p hp

#print axioms preserve
end WNPlane.MapDirections
