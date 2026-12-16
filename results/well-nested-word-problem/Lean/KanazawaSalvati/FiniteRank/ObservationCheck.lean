import KanazawaSalvati.FiniteRank.ObservationEncoding
import KanazawaSalvati.FiniteRank.RationalDecision

/-! Boolean feasibility of finite observations, with independently numbered
time indices, interval indices, and left/right endpoints. -/
namespace WellNestedWordProblem.MCFG.FiniteRank
namespace RationalExpr

/-- Number the variables of a comparison system before Fourier–Motzkin elimination. -/
def feasibleWith {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    (cs : List (RationalExpr ι × RationalExpr ι)) : Bool :=
  feasible (cs.map fun p => (p.1.rename e, p.2.rename e))

theorem feasibleWith_iff {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    (cs : List (RationalExpr ι × RationalExpr ι)) :
    feasibleWith e cs = true ↔ ∃ x : ι → ℚ, Satisfied cs x := by
  let renameRow (p : RationalExpr ι × RationalExpr ι) := (p.1.rename e,p.2.rename e)
  have sat (y : Fin n → ℚ) : Satisfied (cs.map renameRow) y ↔ Satisfied cs (y ∘ e) := by
    constructor
    · intro ok p hp
      simpa only [renameRow,eval_rename] using ok (renameRow p) (List.mem_map_of_mem hp)
    · intro ok u hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      simpa only [renameRow,eval_rename] using ok p hp
  change feasible (cs.map renameRow) = true ↔ _
  rw [feasible_iff]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y ∘ e,(sat y).mp hy⟩
  · rintro ⟨x,hx⟩
    exact ⟨x ∘ e.symm,(sat _).mpr (by simpa [Function.comp_def] using hx)⟩

/-- A particular rational assignment satisfies exactly the same weak
comparisons after embedding each of its entries in the reals. -/
theorem satisfied_cast {ι : Type*} (cs : List (RationalExpr ι × RationalExpr ι)) (x : ι → ℚ) :
    Satisfied cs (fun i => (x i : ℝ)) ↔ Satisfied cs x := by
  simp only [Satisfied,eval_cast,Rat.cast_le]

end RationalExpr
namespace ObservationEncoding

/-- A consecutive integer number for each endpoint of an observation. -/
def endpointIndex {τ : Type*} {m : ℕ} (e : τ ≃ Fin m) (r : ℕ) :
    (τ × Fin r × Bool) ≃ Fin (m*(r*2)) :=
  (e.prodCongr (((Equiv.refl (Fin r)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finProdFinEquiv

/-- Check observations on a finite clock with a supplied enumeration. -/
def checkWith {τ : Type*} [Fintype τ] [LinearOrder τ] {m : ℕ} (e : τ ≃ Fin m)
    (r : ℕ) (clock : τ → ℚ) (X Y : RationalExpr Unit) (ε : ℚ) : Bool :=
  RationalExpr.feasibleWith (endpointIndex e r) (rows r clock X Y ε)

theorem checkWith_iff {τ : Type*} [Fintype τ] [LinearOrder τ] {m : ℕ} (e : τ ≃ Fin m)
    (r : ℕ) (clock : τ → ℚ) (X Y : RationalExpr Unit) (ε : ℚ) :
    checkWith e r clock X Y ε = true ↔
      ∃ x : (τ × Fin r × Bool) → ℚ, RationalExpr.Satisfied (rows r clock X Y ε) x :=
  RationalExpr.feasibleWith_iff ..

/-- Run a finite observation check from rational numerical inputs. -/
def check {m : ℕ} (r : ℕ) (clock : Fin m → ℚ) (X Y : RationalExpr Unit) (ε : ℚ) : Bool :=
  checkWith (Equiv.refl _) r clock X Y ε

theorem check_iff {m : ℕ} (r : ℕ) (clock : Fin m → ℚ) (X Y : RationalExpr Unit) (ε : ℚ) :
    check r clock X Y ε = true ↔
      ∃ x : (Fin m × Fin r × Bool) → ℚ, RationalExpr.Satisfied (rows r clock X Y ε) x :=
  checkWith_iff (Equiv.refl _) r clock X Y ε

/-- Pull a real endpoint array back along an order isomorphism of clocks.
Neighboring times remain neighbors, so all the nesting tests are preserved. -/
theorem pull_satisfied {τ σ : Type*} [LinearOrder τ] [LinearOrder σ]
    [Fintype τ] [Fintype σ] (e : τ ≃o σ) {r : ℕ} {clock : σ → ℚ}
    {X Y : RationalExpr Unit} {ε : ℚ} {x : (σ × Fin r × Bool) → ℝ}
    (ok : RationalExpr.Satisfied (rows r clock X Y ε) x) :
    RationalExpr.Satisfied (rows r (clock ∘ e) X Y ε) (fun k => x (e k.1,k.2)) := by
  rw [satisfies] at ok ⊢
  intro t
  have h := ok (e t)
  refine ⟨h.1,h.2.1,h.2.2.1,fun s hs => h.2.2.2 (e s) ?_⟩
  refine ⟨e.strictMono hs.1,fun {u} hsu hut => ?_⟩
  exact hs.2 (by simpa using e.symm.strictMono hsu : s < e.symm u)
    (by simpa using e.symm.strictMono hut)

/-- A finite ordered clock can be exported as a table indexed by consecutive
natural numbers, with the same acceptance result. -/
theorem check_orderIso_iff {τ : Type*} [Fintype τ] [LinearOrder τ] {m : ℕ} (e : τ ≃o Fin m)
    (r : ℕ) (clock : τ → ℚ) (X Y : RationalExpr Unit) (ε : ℚ) :
    check r (clock ∘ e.symm) X Y ε = true ↔
      ∃ x : (τ × Fin r × Bool) → ℚ, RationalExpr.Satisfied (rows r clock X Y ε) x := by
  rw [check_iff]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun k => x (e k.1,k.2),(RationalExpr.satisfied_cast ..).mp ?_⟩
    simpa [Function.comp_def] using pull_satisfied e ((RationalExpr.satisfied_cast _ _).mpr hx)
  · rintro ⟨x,hx⟩
    refine ⟨fun k => x (e.symm k.1,k.2),(RationalExpr.satisfied_cast ..).mp ?_⟩
    exact pull_satisfied e.symm ((RationalExpr.satisfied_cast _ _).mpr hx)

end ObservationEncoding
end WellNestedWordProblem.MCFG.FiniteRank
