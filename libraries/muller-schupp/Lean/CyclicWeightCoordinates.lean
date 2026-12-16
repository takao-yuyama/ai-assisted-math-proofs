import CheckedPathLanguages

/-! Finite sets of right-coset representatives with signed integer coordinates.
For finite groups the coordinate is always zero. No normality is needed. -/

namespace MullerSchupp.CyclicWeightCoordinates
open MullerSchupp.CheckedPathLanguages MullerSchupp.GroupComparisons MullerSchupp.ParentCosets
variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one
local prefix:max "ι" => GroupLaw.inv

theorem left_strip (x y : G) : ι x ⋆ (x ⋆ y) = y := by
  rw [← GroupLaw.assoc,GroupLaw.inv_mul,GroupLaw.one_mul]

theorem right_strip (x y : G) : (y ⋆ ι x) ⋆ x = y := by simp [GroupLaw.assoc]

private theorem inv_inv (x : G) : ι (ι x) = x := by
  calc ι (ι x) = ι (ι x) ⋆ (ι x ⋆ x) := by simp
       _ = x := left_strip _ _

private theorem pow_unit (n : Nat) : pow (𝟙 : G) n = 𝟙 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow,ih]

def zpow (z : G) : Int → G
  | .ofNat n => pow z n
  | .negSucc n => pow (ι z) (n+1)

@[simp] theorem zpow_zero (z : G) : zpow z 0 = 𝟙 := rfl
@[simp] theorem zpow_nat (z : G) (n : Nat) : zpow z (n : Int) = pow z n := rfl

theorem zpow_neg_nat (z : G) (n : Nat) : zpow z (-(n : Int)) = ι (pow z n) := by
  cases n with
  | zero => exact pow_inv z 0
  | succ n => exact pow_inv z (n+1)

theorem zpow_up (z : G) (n : Int) : zpow z (n + 1) = zpow z n ⋆ z := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero => simp [zpow,pow]
    | succ k =>
      change pow (ι z) (k+1) = (pow (ι z) (k+1) ⋆ ι z) ⋆ z
      simp [GroupLaw.assoc]

theorem zpow_down (z : G) (n : Int) : zpow z (n - 1) = zpow z n ⋆ ι z := by
  have h := zpow_up z (n - 1)
  rw [show n - 1 + 1 = n by omega] at h
  conv => rhs; rw [h]
  simp [GroupLaw.assoc]

private theorem int_steps (P : Int → Prop) (zero : P 0)
    (up : ∀ i, P i → P (i+1)) (down : ∀ i, P i → P (i-1)) : ∀ i, P i := by
  intro i
  cases i with
  | ofNat n =>
    induction n with
    | zero => exact zero
    | succ n ih => exact up _ ih
  | negSucc n =>
    induction n with
    | zero => exact down 0 zero
    | succ n ih => exact down _ ih

theorem zpow_add (z : G) (i j : Int) : zpow z (i + j) = zpow z i ⋆ zpow z j := by
  apply int_steps (fun j => zpow z (i+j) = zpow z i ⋆ zpow z j) _ _ _ j
  · simp
  · intro k ih
    rw [show i+(k+1) = (i+k)+1 by omega,zpow_up,zpow_up,ih,GroupLaw.assoc]
  · intro k ih
    rw [show i+(k-1) = (i+k)-1 by omega,zpow_down,zpow_down,ih,GroupLaw.assoc]

theorem zpow_infinite_kernel {z : G} (inf : InfiniteOrder z) (n : Int) (trivial : zpow z n = 𝟙) : n = 0 := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (inf (n+1) (by omega) trivial)
  | negSucc n =>
    change pow (ι z) (n+1) = 𝟙 at trivial
    rw [pow_inv] at trivial
    have h := GroupLaw.mul_inv (pow z (n+1))
    rw [trivial,GroupLaw.mul_one] at h
    exact False.elim (inf (n+1) (by omega) h)

theorem pow_mod {z : G} {period : Nat} (torsion : pow z period = 𝟙) (m : Nat) :
    pow z m = pow z (m % period) := by
  calc pow z m = pow z (m % period + period * (m / period)) := congrArg _ (Nat.mod_add_div ..).symm
       _ = _ := by rw [pow_add,← pow_mul,torsion,pow_unit,GroupLaw.mul_one]

/-- The permitted integers form an additive subgroup on which exp has
trivial kernel. Every h has a representation exp(k) r with a listed r. -/
structure Frame (H : G → Prop) where
  reps : List G
  one_rep : 𝟙 ∈ reps
  inGroup : ∀ r ∈ reps, H r
  exp : Int → G
  zero : exp 0 = 𝟙
  add : ∀ i j, exp (i+j) = exp i ⋆ exp j
  allowed : Int → Prop
  allow_zero : allowed 0
  allow_add : ∀ {i j}, allowed i → allowed j → allowed (i+j)
  allow_neg : ∀ {i}, allowed i → allowed (-i)
  kernel : ∀ i, allowed i → exp i = 𝟙 → i = 0
  cover : ∀ g, H g → ∃ r ∈ reps, ∃ k, allowed k ∧ g = exp k ⋆ r

/-- Includes the finite-group case. A finite-order cyclic subgroup has a
finite list of powers, so a finite ambient subgroup can use zero coordinates. -/
theorem frame_of_virtually_cyclic {xs : List G} (vc : VirtuallyCyclic (Generated xs)) :
    Nonempty (Frame (Generated xs)) := by
  classical
  obtain ⟨z,hz,reps,members,cover⟩ := vc
  by_cases inf : InfiniteOrder z
  · refine ⟨⟨𝟙 :: reps, by simp, ?_, zpow z, rfl, zpow_add z, fun _ => True, trivial,
      fun _ _ => trivial, fun _ => trivial, fun i _ h => zpow_infinite_kernel inf i h, ?_⟩⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | m
      · exact .one
      · exact members _ m
    · intro g hg
      obtain ⟨r,hr,n,pos | neg⟩ := cover g hg
      · exact ⟨r,by simp [hr],(n : Int),trivial,pos⟩
      · exact ⟨r,by simp [hr],-(n : Int),trivial,by simpa [zpow_neg_nat] using neg⟩
  · have existsPeriod : ∃ p : Nat, 0 < p ∧ pow z p = 𝟙 := by
      apply Classical.byContradiction
      intro none
      apply inf
      intro p hp trivial
      exact none ⟨p,hp,trivial⟩
    obtain ⟨p,positive,torsion⟩ := existsPeriod
    let powers := (List.range p).flatMap fun n => [pow z n,ι (pow z n)]
    let elems := reps.flatMap fun r => powers.map fun x => x ⋆ r
    have powIn (n : Nat) : Generated xs (pow z n) := by
      induction n with
      | zero => exact .one
      | succ n ih => exact .mul ih hz
    have elemIn (g : G) (hg : g ∈ elems) : Generated xs g := by
      obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hg
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl
      · exact .mul (powIn n) (members r hr)
      · exact .mul (.inv (powIn n)) (members r hr)
    have all (g : G) (hg : Generated xs g) : g ∈ elems := by
      obtain ⟨r,hr,n,eq⟩ := cover g hg
      rw [pow_mod torsion n] at eq
      have small := List.mem_range.mpr (Nat.mod_lt n positive)
      apply List.mem_flatMap.mpr
      refine ⟨r,hr,?_⟩
      rcases eq with rfl | rfl
      · exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨_,small,by simp⟩,rfl⟩
      · exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨_,small,by simp⟩,rfl⟩
    exact ⟨⟨elems,all _ .one,elemIn,fun _ => 𝟙,rfl,fun _ _ => by simp,fun i => i=0,
      rfl,fun h k => by simp [h,k],fun h => by simp [h],fun _ h _ => h,
      fun g hg => ⟨g,all g hg,0,rfl,by simp⟩⟩⟩

end MullerSchupp.CyclicWeightCoordinates
