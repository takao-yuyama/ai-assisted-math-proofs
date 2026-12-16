import WNIntegralPowerEquations

/-! Simultaneous preservation of finitely many strict inequations at zero
along every sufficiently large multiple of a common positive integer. -/
namespace WellNestedWordProblem.PowerInequations
open WellNestedWordProblem.PathEquations WellNestedWordProblem.IntegralPowerEquations
open WNPlane WNPlane.ShortCoset
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G] {ev : T→G}

theorem semilinear (m : Marking ev) (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (p : Expr G G) : IsSemilinearSet {n : ℕ | value p n=1} := by
  obtain ⟨w,hw⟩ := affine p 0
  let same : ℕ →+ (Unit→ℕ) := ⟨⟨fun n _ => n,rfl⟩,fun _ _ => rfl⟩
  have h := (WellNestedWordProblem.Geometry.Itineraries.equation m wp (code w (value p 0))).preimage same
  convert h using 1
  ext n
  change value p n=1 ↔ Transversal.polynomial (code w (value p 0)) n=1
  rw [code_val,←hw,zero_add]

def dilate (p : Expr G G) (d : ℕ) : Expr G G := p.bind (fun a => .var (a^d))

theorem dilate_at (p : Expr G G) (d : ℕ) (z : ℤ) :
    value (dilate p d) z=value p ((d:ℤ)*z) := by
  simp only [dilate,value,Expr.eval_bind,Expr.eval, zpow_mul,zpow_natCast]

theorem progression (tf : TorsionFiniteWP) (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (p : Expr G G) (at_zero : value p 0≠1) :
    ∃ d : ℕ,0<d ∧ ∃ K : ℕ,∀ n : ℕ,K≤n → value p ((d*n : ℕ):ℤ)≠1 := by
  obtain ⟨k,d,pos,step⟩ := Nat.isSemilinearSet_iff_ultimately_periodic.mp (semilinear m wp p)
  refine ⟨d,pos,k,?_⟩
  have e (n : ℕ) (h : k≤n) : value p ((d*n:ℕ):ℤ)=1 ↔ value p ((d*(n+1):ℕ):ℤ)=1 := by
    simpa only [Nat.mul_succ,Set.mem_ofPred_eq] using step (d*n) (h.trans (Nat.le_mul_of_pos_left _ pos))
  have agree (j : ℕ) : value p ((d*k:ℕ):ℤ)=1 ↔ value p ((d*(k+j):ℕ):ℤ)=1 := by
    induction j with
    | zero => simp
    | succ j ih => exact ih.trans (e (k+j) (by omega))
  intro n hn hit
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have base := (agree j).mpr hit
  have all (N : ℕ) (hN : k≤N) : value (dilate p d) N=1 := by
    rw [dilate_at,←Nat.cast_mul]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hN
    exact (agree r).mp base
  have contradiction := word_problem_extension tf m wp (dilate p d) k all 0
  exact at_zero (by simpa [dilate_at] using contradiction)

theorem simultaneous (tf : TorsionFiniteWP) (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (ps : List (Expr G G)) (at_zero : ∀ p∈ps,value p 0≠1) :
    ∃ d : ℕ,0<d ∧ ∃ K : ℕ,∀ n : ℕ,K≤n → ∀ p∈ps,value p ((d*n:ℕ):ℤ)≠1 := by
  induction ps with
  | nil => exact ⟨1,by decide,0,by simp⟩
  | cons p ps ih =>
    obtain ⟨d,hd,K,h⟩ := progression tf m wp p (at_zero p (by simp))
    obtain ⟨e,he,M,t⟩ := ih (fun q hq => at_zero q (by simp [hq]))
    refine ⟨d*e,Nat.mul_pos hd he,max K M,?_⟩
    intro n hn q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · simpa only [Nat.mul_assoc] using h (e*n) ((le_max_left _ _).trans (hn.trans (Nat.le_mul_of_pos_left _ he)))
    · have ne := t (d*n) ((le_max_right _ _).trans (hn.trans (Nat.le_mul_of_pos_left _ hd))) q hq
      simpa only [←Nat.mul_assoc,Nat.mul_comm e d] using ne

#print axioms semilinear
#print axioms simultaneous
end WellNestedWordProblem.PowerInequations
