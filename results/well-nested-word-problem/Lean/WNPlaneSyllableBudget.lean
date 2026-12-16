import HeadFiniteFibers
import Mathlib.Tactic

/-! In a binary derivation, positive-width nodes occur only linearly
often if equal-width chains have bounded remaining length. Bounded
zero-width subtrees then give a linear bound on all nodes. -/
namespace WNPlane.SyllableBudget
open TreeAdjoiningLanguages.HeadFiniteFibers (nodes mass)
private abbrev DTree := TreeAdjoiningLanguages.HeadFiniteFibers.Tree
variable {N : Type}

def positive (w : DTree N→ℕ) : DTree N→ℕ
  | t@(.leaf ..) => if w t=0 then 0 else 1
  | t@(.fork _ l r) => (if w t=0 then 0 else 1)+positive w l+positive w r

def Conditions (w level : DTree N→ℕ) (K Z : ℕ) (t : DTree N) : Prop :=
  level t≤K ∧ (w t=0→nodes t≤Z) ∧ match t with
    | .leaf .. => True
    | .fork _ l r => w l + w r ≤ w t ∧
        (0<w l→w l=w t→level l<level t) ∧ (0<w r→w r=w t→level r<level t) ∧
        Conditions w level K Z l ∧ Conditions w level K Z r

private theorem level_cap {w level : DTree N→ℕ} {K Z : ℕ} {t : DTree N} (ok : Conditions w level K Z t) : level t≤K := by
  cases t <;> exact ok.1

private theorem zero_cap {w level : DTree N→ℕ} {K Z : ℕ} {t : DTree N} (ok : Conditions w level K Z t) (zero : w t=0) : nodes t≤Z := by
  cases t <;> exact ok.2.1 zero

private def credit (K w h : ℕ) : ℤ :=
  if w=0 then 0 else (2*(K:ℤ)+2)*w - (2*(K:ℤ)+1) + h

private theorem credit_pos (K a h : ℕ) (nz : 0<a) : 1≤credit K a h := by
  rw [credit,ite_eq_right (Nat.ne_of_gt nz)]
  have A : (1:ℤ)≤a := by exact_mod_cast nz
  have B : 0≤(K:ℤ) := by positivity
  have C : 0≤(h:ℤ) := by positivity
  nlinarith [mul_nonneg B (sub_nonneg.mpr A)]

private theorem distribute {K w u v h i j : ℕ} (hi : i≤K) (hj : j≤K) (large : 0<w)
    (conserve : u+v≤w) (atLeft : 0<u→u=w→i<h) (atRight : 0<v→v=w→j<h) :
    1+credit K u i+credit K v j≤credit K w h := by
  have A : (u:ℤ)+v≤w := by exact_mod_cast conserve
  have H : (i:ℤ)≤K := by exact_mod_cast hi
  have J : (j:ℤ)≤K := by exact_mod_cast hj
  have P : (0:ℤ)≤K := by positivity
  have Q : (0:ℤ)≤h := by positivity
  simp only [credit,ite_eq_right (Nat.ne_of_gt large)]
  by_cases left : u=0 <;> by_cases right : v=0
  · subst u; subst v
    simp only [ite_true,add_zero]
    have g := credit_pos K w h large
    simpa only [credit,ite_eq_right (Nat.ne_of_gt large)] using g
  · subst u
    simp only [ite_true,ite_eq_right right,add_zero]
    by_cases eq : v=w
    · subst v; have lt : (j:ℤ)<h := by exact_mod_cast atRight (by omega) rfl
      omega
    · have pad : (v:ℤ)+1≤w := by exact_mod_cast (show v+1≤w by omega)
      nlinarith [mul_nonneg P (sub_nonneg.mpr pad)]
  · subst v
    simp only [ite_true,ite_eq_right left,add_zero]
    by_cases eq : u=w
    · subst u; have lt : (i:ℤ)<h := by exact_mod_cast atLeft (by omega) rfl
      omega
    · have pad : (u:ℤ)+1≤w := by exact_mod_cast (show u+1≤w by omega)
      nlinarith [mul_nonneg P (sub_nonneg.mpr pad)]
  · simp only [ite_eq_right left,ite_eq_right right]
    nlinarith [mul_nonneg P (sub_nonneg.mpr A)]

theorem positive_bound {w level : DTree N→ℕ} {K Z : ℕ} {t : DTree N} (ok : Conditions w level K Z t) :
    (positive w t:ℤ) ≤ credit K (w t) (level t) := by
  induction t with
  | leaf n a b =>
    by_cases zero : w (.leaf n a b)=0
    · simp [positive,credit,zero]
    · simpa only [positive,ite_eq_right zero,Nat.cast_one] using credit_pos K _ (level _) (Nat.pos_of_ne_zero zero)
  | fork n l r ih jl =>
    obtain ⟨_,_,bw,left,right,ol,orr⟩ := ok
    have le := ih ol
    have re := jl orr
    by_cases zero : w (.fork n l r)=0
    · have wl : w l=0 := by omega
      have wr : w r=0 := by omega
      simp [credit,wl] at le
      simp [credit,wr] at re
      simp [positive,zero,credit]; omega
    · have step := distribute (level_cap ol) (level_cap orr) (Nat.pos_of_ne_zero zero) bw left right
      simp only [positive,ite_eq_right zero,Nat.cast_add,Nat.cast_one]; linarith

theorem node_bound_aux {w level : DTree N→ℕ} {K Z : ℕ} {t : DTree N} (ok : Conditions w level K Z t) :
    nodes t ≤ (2*Z+1)*positive w t+Z := by
  by_cases zero : w t=0
  · exact (zero_cap ok zero).trans (by omega)
  · induction t with
    | leaf n a b => simp [positive,zero,nodes,mass]; omega
    | fork n l r ih jr =>
      obtain ⟨_,_,_,_,_,ol,orr⟩ := ok
      have lbound : nodes l≤(2*Z+1)*positive w l+Z := by
        by_cases z : w l=0
        · exact (zero_cap ol z).trans (by omega)
        · exact ih ol z
      have rbound : nodes r≤(2*Z+1)*positive w r+Z := by
        by_cases z : w r=0
        · exact (zero_cap orr z).trans (by omega)
        · exact jr orr z
      change 1+nodes l+nodes r≤_
      simp only [positive,ite_eq_right zero,Nat.mul_add,Nat.mul_one]
      omega

theorem linear_size {w level : DTree N→ℕ} {K Z : ℕ} {t : DTree N} (ok : Conditions w level K Z t) :
    nodes t≤((2*Z+1)*(2*K+2)+Z)*(w t+1) := by
  have enough : positive w t≤(2*K+2)*(w t+1) := by
    have bound := positive_bound ok
    by_cases zero : w t=0
    · simp only [credit,ite_eq_left zero] at bound; omega
    · rw [credit,ite_eq_right zero] at bound
      have lim : (level t:ℤ)≤K := by exact_mod_cast level_cap ok
      exact_mod_cast (show (positive w t:ℤ)≤(2*(K:ℤ)+2)*((w t:ℤ)+1) by nlinarith)
  have bound := node_bound_aux ok
  calc nodes t ≤ (2*Z+1)*((2*K+2)*(w t+1))+Z := bound.trans (by gcongr)
       _ ≤ _ := by nlinarith [Nat.zero_le (Z*w t)]

#print axioms linear_size
end WNPlane.SyllableBudget
