import WNPlaneCommensurator
import Mathlib.Tactic

/-! Section 5: once products of sufficiently large powers in two different
directions have infinite order, finitely many maps to the group can be
made simultaneously infinite on one element. No conclusion on the order
of such products is assumed for related directions. -/
namespace WellNestedWordProblem.SimultaneousOrder
open MullerSchupp.ParentCosets (Related UpToInv)
attribute [local instance] WNPlane.projectInstance
variable {G H I : Type} [Group G] [Group H]

def DifferentPowers (G : Type) [Group G] : Prop :=
  ∀ a b : G, ¬ IsOfFinOrder a → ¬ IsOfFinOrder b → ¬ Related a b →
    ∃ D : ℕ, ∀ l n : ℕ, D≤l → D≤n → ¬ IsOfFinOrder (a^l*b^n)

private theorem power_infinite {a : G} (inf : ¬ IsOfFinOrder a) {e : ℤ} (ne : e≠0) :
    ¬ IsOfFinOrder (a^e) := by
  cases e with
  | ofNat e =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast,isOfFinOrder_pow,inf,false_or]
    intro h; subst e; exact ne rfl
  | negSucc e => simp [zpow_negSucc,isOfFinOrder_inv_iff,isOfFinOrder_pow,inf]

private theorem related_pair {a b : G} (inf : ¬ IsOfFinOrder b) (rel : Related a b) :
    ∃ d B : ℕ, 0<d ∧ ∀ u v : ℕ, 0<u → B<v → ¬ IsOfFinOrder (a^(d*u)*b^(d*u*v)) := by
  obtain ⟨p,q,hp,hq,h⟩ := rel
  unfold UpToInv at h
  rw [WNPlane.natPow_project,WNPlane.natPow_project] at h
  change a^p=b^q ∨ a^p=(b^q)⁻¹ at h
  refine ⟨p*q,q,Nat.mul_pos hp hq,?_⟩
  intro u v hu hv
  let c := b^q
  have ci : ¬IsOfFinOrder c := by simp [c,isOfFinOrder_pow,inf,ne_of_gt hq]
  have first : a^(p*q*u)=(a^p)^(q*u) := by rw [←pow_mul]; congr 1; ring
  have last : b^(p*q*u*v)=c^(p*u*v) := by dsimp [c]; rw [←pow_mul]; congr 1; ring
  rw [first,last]
  rcases h with same | opposite
  · change a^p=c at same
    rw [same,←pow_add,isOfFinOrder_pow]
    simp [ci,ne_of_gt (Nat.mul_pos hq hu)]
  · change a^p=c⁻¹ at opposite
    rw [opposite,inv_pow]
    have eq : (c^(q*u))⁻¹ * c^(p*u*v)=c^(-((q*u:ℕ):ℤ)+(p*u*v:ℕ)) := by rw [zpow_add,zpow_neg,zpow_natCast,zpow_natCast]
    rw [eq]
    apply power_infinite ci
    have more : q < p*v := lt_of_lt_of_le hv (Nat.le_mul_of_pos_left v hp)
    have lt : q*u < p*u*v := by simpa only [mul_right_comm] using Nat.mul_lt_mul_of_pos_right more hu
    omega

private theorem pair {a b : G} (diff : DifferentPowers G) (oneInf : ¬IsOfFinOrder a ∨ ¬IsOfFinOrder b) :
    ∃ d B : ℕ, 0<d ∧ ∀ u v : ℕ, 0<u → B<v → ¬ IsOfFinOrder (a^(d*u)*b^(d*u*v)) := by
  by_cases fa : IsOfFinOrder a
  · obtain ⟨d,hd,e⟩ := fa.exists_pow_eq_one
    refine ⟨d,0,hd,?_⟩
    intro u v hu hv
    rw [pow_mul,e,one_pow,one_mul,isOfFinOrder_pow]
    simp [oneInf.resolve_left (not_not_intro fa), ne_of_gt (Nat.mul_pos (Nat.mul_pos hd hu) hv)]
  by_cases fb : IsOfFinOrder b
  · obtain ⟨d,hd,e⟩ := fb.exists_pow_eq_one
    refine ⟨d,0,hd,?_⟩
    intro u v hu hv
    rw [Nat.mul_assoc,pow_mul b,e,one_pow,mul_one,isOfFinOrder_pow]
    simp [fa,ne_of_gt (Nat.mul_pos hd hu)]
  by_cases related : Related a b
  · exact related_pair fb related
  · obtain ⟨D,hD⟩ := diff a b fa fb related
    refine ⟨D+1,0,Nat.succ_pos _,?_⟩
    intro u v hu hv
    have small : D≤(D+1)*u := (Nat.le_succ D).trans (Nat.le_mul_of_pos_right _ hu)
    exact hD _ _ small (small.trans (Nat.le_mul_of_pos_right _ hv))

theorem combine (diff : DifferentPowers G) (f : I→H→*G) (s : Finset I) (x y : H)
    (ok : ∀ i∈s, ¬IsOfFinOrder (f i x) ∨ ¬IsOfFinOrder (f i y)) :
    ∃ d B : ℕ, 0<d ∧ ∀ u v : ℕ, 0<u → B<v → ∀ i∈s, ¬IsOfFinOrder (f i (x^(d*u)*y^(d*u*v))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,A,ha,hA⟩ := pair diff (ok i (Finset.mem_insert_self _ _))
    obtain ⟨b,B,hb,hB⟩ := ih (fun j hj => ok j (Finset.mem_insert_of_mem hj))
    refine ⟨a*b,max A B,Nat.mul_pos ha hb,?_⟩
    intro u v hu hv j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa only [map_mul,map_pow,Nat.mul_assoc] using hA (b*u) v (Nat.mul_pos hb hu) (lt_of_le_of_lt (le_max_left _ _) hv)
    · have eq : a*b*u=b*(a*u) := by ring
      simpa only [eq] using hB (a*u) v (Nat.mul_pos ha hu) (lt_of_le_of_lt (le_max_right _ _) hv) j hj

theorem simultaneous (diff : DifferentPowers G) (f : I→H→*G) (s : Finset I)
    (witness : ∀ i∈s, ∃ x, ¬IsOfFinOrder (f i x)) :
    ∃ x, ∀ i∈s, ¬IsOfFinOrder (f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨y,hy⟩ := witness i (Finset.mem_insert_self _ _)
    obtain ⟨x,hx⟩ := ih (fun j hj => witness j (Finset.mem_insert_of_mem hj))
    obtain ⟨d,B,_,h⟩ := combine diff f (insert i s) x y (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inr hy
      · exact Or.inl (hx _ hj))
    exact ⟨_,h 1 (B+1) (by decide) (Nat.lt_succ_self _)⟩

#print axioms simultaneous
end WellNestedWordProblem.SimultaneousOrder
