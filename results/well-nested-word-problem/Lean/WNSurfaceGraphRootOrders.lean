import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.Finite.Basic
namespace WellNestedWordProblem.SurfaceGraph.Degree

theorem common_prime (d:Fin b→ℕ) (pos:∀i,0<d i) : ∃p:ℕ,p.Prime ∧ 2<p ∧ ∀i,d i∣p-1 := by
  let L := ∏i,d i
  have all (i) : d i∣L := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have nz : L≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>(pos i).ne')
  obtain ⟨p,hp,large,modP⟩ := Nat.exists_prime_gt_modEq_one 2 nz
  have div : L∣p-1 := (Nat.modEq_iff_dvd' (by omega : 1≤p)).mp modP.symm
  exact ⟨p,hp,large,fun i=>(all i).trans div⟩

theorem roots_of_orders (p:ℕ) [Fact p.Prime] (d:Fin b→ℕ) (dv:∀i,d i∣p-1) :
    ∃z:Fin b→(ZMod p)ˣ,∀i,orderOf (z i)=d i := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at ha
  exact ⟨fun i=>a^(orderOf a/d i),fun i=>orderOf_pow_orderOf_div (orderOf_pos a).ne' (ha ▸ dv i)⟩

theorem coe_period {F:Type} [Field F] (z:Fˣ) (n:ℕ) : (z:F)^n=1 ↔ orderOf z∣n := by
  rw [orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h=>Units.ext h,fun h=>congrArg Units.val h⟩

theorem unequal_inverse {F:Type} [Field F] (z:Fˣ) (large:2<orderOf z) : (z:F)≠(z:F)⁻¹ := by
  intro same
  have two:(z:F)^2=1 := (pow_two _).trans ((congrArg ((z:F)*·) same).trans (mul_inv_cancel₀ z.ne_zero))
  have dvd := (coe_period z 2).mp two
  have := Nat.le_of_dvd (by decide : 0<2) dvd
  omega
end WellNestedWordProblem.SurfaceGraph.Degree
