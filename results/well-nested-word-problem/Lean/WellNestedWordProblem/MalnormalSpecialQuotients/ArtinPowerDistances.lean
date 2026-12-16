import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConvexLocal

/-! Rectangles bounded by powers of two distinct commuting Artin
generators are geodesic along either pair of meeting sides. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L : Type} (E : L→L→Prop)

private theorem constant_trace_sign (a : L) (s : Bool) (w : Word L) (g : Artin E)
    (signs : ∀ b∈w, b.1=a → b.2=s) :
    ∀ c∈trace E a g w, c.2=s := by
  classical
  induction w generalizing g with
  | nil => simp [trace]
  | cons b w ih =>
    obtain ⟨k,t⟩ := b
    have tail : ∀ b∈w, b.1=a → b.2=s := fun b h => signs b (List.mem_cons_of_mem _ h)
    by_cases eq : a=k
    · subst k
      rw [trace,ite_eq_left rfl]
      intro c hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact signs (a,t) List.mem_cons_self rfl
      · exact ih g tail c h
    · rw [trace,ite_eq_right eq]
      exact ih _ tail

private theorem constant_sign_reduced {B : Type} (s : Bool) (w : List (B×Bool))
    (signs : ∀ c∈w, c.2=s) : FreeGroup.IsReduced w := by
  induction w with
  | nil => exact FreeGroup.IsReduced.nil
  | cons d w ih =>
    have tail : ∀ c∈w, c.2=s := fun c h => signs c (List.mem_cons_of_mem _ h)
    cases w with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons c rest =>
      obtain ⟨a,p⟩ := d
      obtain ⟨b,q⟩ := c
      exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ =>
        (signs (a,p) List.mem_cons_self).trans (tail (b,q) List.mem_cons_self).symm,ih tail⟩

theorem minimal_of_uniform_sign_by_color (w : Word L)
    (signs : ∀ a : L, ∃ s : Bool, ∀ b∈w, b.1=a → b.2=s) : Minimal E w := by
  apply minimal_of_reduced E 1
  intro a
  obtain ⟨s,h⟩ := signs a
  exact constant_sign_reduced s _ (constant_trace_sign E a s w 1 h)

private def powerWord (a : L) (m : ℤ) : Word L := List.replicate m.natAbs (a,decide (0≤m))

private theorem eval_replicate_letter (a : L) (s : Bool) (n : ℕ) :
    eval E (List.replicate n (a,s))=letter E (a,s)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,cons_eval,ih,pow_succ']

private theorem eval_power_word (a : L) (m : ℤ) : eval E (powerWord a m)=gen E a^m := by
  rw [powerWord,eval_replicate_letter]
  cases m with
  | ofNat n => simp [letter, SquarePaths.signed]
  | negSucc n =>
    have neg : ¬0≤Int.negSucc n := Int.not_le.mpr (Int.negSucc_lt_zero n)
    rw [decide_eq_false neg]
    change (gen E a)⁻¹ ^ (n+1)=gen E a^(Int.negSucc n)
    rw [show Int.negSucc n=-(↑(n+1) : ℤ) from rfl,zpow_neg,zpow_natCast,inv_pow]

private theorem power_word_minimal (a : L) (m : ℤ) : Minimal E (powerWord a m) := by
  apply minimal_of_uniform_sign_by_color
  intro c
  refine ⟨decide (0≤m),fun b h _ => ?_⟩
  exact congrArg Prod.snd ((List.mem_replicate.mp h).2)

theorem artin_size_generator_zpow (a : L) (m : ℤ) : size E (gen E a^m)=m.natAbs := by
  rw [←eval_power_word E,size_eq E _ (power_word_minimal E a m)]
  simp [powerWord]

theorem artin_size_two_distinct_zpowers {a b : L} (ne : a≠b) (m n : ℤ) :
    size E (gen E a^m*gen E b^n)=m.natAbs+n.natAbs := by
  have minimal : Minimal E (powerWord a m++powerWord b n) := by
    apply minimal_of_uniform_sign_by_color
    intro c
    classical
    refine ⟨if c=a then decide (0≤m) else decide (0≤n),?_⟩
    intro d hd h
    rcases List.mem_append.mp hd with left | right
    · obtain rfl := (List.mem_replicate.mp left).2
      subst c
      simp
    · obtain rfl := (List.mem_replicate.mp right).2
      subst c
      simp [ne.symm]
  have read : eval E (powerWord a m++powerWord b n)=gen E a^m*gen E b^n := by
    rw [app_eval,eval_power_word,eval_power_word]
  rw [←read,size_eq E _ minimal]
  simp [powerWord]

theorem artin_rectangle_corner_interval [Fintype L] {a b : L}
    (ne : a≠b) (comm : E a b) (g : Artin E) (m n : ℤ) :
    ArtinHull.interval E (g*gen E a^m) (g*gen E a^m*gen E b^n) (g*gen E b^n) := by
  let u := gen E a^m
  let v := gen E b^n
  have swap : Commute u v := (gen_commute comm).zpow_zpow ..
  have first : (g*u)⁻¹*(g*u*v)=v := inv_mul_cancel_left ..
  have across : g*u*v=(g*v)*u := by rw [mul_assoc,swap.eq,mul_assoc]
  have second : (g*u*v)⁻¹*(g*v)=u⁻¹ := by
    rw [across,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  have third : (g*u)⁻¹*(g*v)=u⁻¹*v := by rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  change size E ((g*u)⁻¹*(g*u*v))+size E ((g*u*v)⁻¹*(g*v))=size E ((g*u)⁻¹*(g*v))
  rw [first,second,third,show u⁻¹=gen E a^(-m) from zpow_neg .. |>.symm,
    artin_size_two_distinct_zpowers E ne,artin_size_generator_zpow,artin_size_generator_zpow,Int.natAbs_neg]
  exact Nat.add_comm _ _

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords.artin_rectangle_corner_interval
