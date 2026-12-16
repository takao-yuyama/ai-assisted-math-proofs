import WNExchangeTorsionCount
import Mathlib.GroupTheory.Torsion

/-! Transfer of normalized one-variable equation estimates to a counting
bound for finite samples of a torsion subgroup. -/
namespace WellNestedWordProblem.Exchange.TorsionGrowth
open WellNestedWordProblem.Exchange.Period WellNestedWordProblem.Exchange.PeriodicCells WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Word
open WellNestedWordProblem.Exchange.TorsionEquation WellNestedWordProblem.Exchange.TorsionCount
open scoped BigOperators Classical
variable {X T G : Type} [Group G]

theorem row_mem {R w : Nat} (e : T → G) (H : Subgroup G) (hr : 0<R) (hw : 0<w)
    (align : w∣R) (spell : X → Fin w → T) (inside : ∀ x, value e (block hw spell x) ∈ H)
    (z : Fin R → X) (n : Nat) :
    value e ((segment (periodic hr (tagged hw hr spell z)) 0 (n*w)).map Prod.fst) ∈ H := by
  induction n with
  | zero => simp [WellNestedWordProblem.Exchange.Period.segment,value]
  | succ n ih =>
    rw [Nat.succ_mul,segment_add,List.map_append,value_append,Nat.zero_add,cell hr hw align spell z _ (by simp)]
    exact H.mul_mem ih (inside _)

/-- An equation with a large fiber exists whenever the polynomial record
cover bounds the sample by `K` times its largest fiber. -/
theorem heavy {Q : Type} (ok : Q → Prop) (h : Q→Nat) {N K : Nat} (pos : 0<N)
    (count : ∀ M : Nat, (∀ p, ok p → h p ≤ M) → N ≤ K*M) (cap : ∀ p, h p ≤ N) :
    ∃ p, ok p ∧ N ≤ K*h p := by
  by_contra! none
  have hk : 0<K := by
    have b := count N (fun p _ => cap p)
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at b
    omega
  have b := count ((N-1)/K) (fun p hq => (Nat.le_div_iff_mul_le hk).2 (by
    rw [Nat.mul_comm]; have := none p hq; omega))
  have lim := Nat.div_mul_le_self (N-1) K
  rw [Nat.mul_comm] at lim
  omega

/-- A root-count estimate in the integer form
`F*(#roots)^q ≤ A*(#samples)^q` bounds the inverse atom size `F`, uniformly
in the ambient order of elements of the torsion subgroup. -/
theorem sample_bound_of_law [Finite T] [Nonempty T] (e : T → G)
    (law : WellNestedWordProblem.Exchange.TorsionRecord.TorsionRecordLaw e) (len : G→Nat) (norm : ∀ u, len (value e u) ≤ u.length) :
    ∃ (k n b d : Nat) (_hn : 0<n), ∀ (X : Type) [Fintype X] [Nonempty X]
      (H : Subgroup G) (_tor : IsMulTorsion H) (w : Nat) (hw : 0<w) (spell : X → Fin w → T),
      (∀ x, value e (block hw spell x) ∈ H) →
      ∀ (F q A : Nat), (∀ P : List (Symbol G), Symbol.var false ∉ P → 0<degree P → degree P≤k →
        WellNestedWordProblem.Exchange.Positive.cost len P ≤ d*(n*w+1) → F * (∑ x, hits (WellNestedWordProblem.Exchange.Mixed.read (value e (block hw spell x)) P = 1))^q ≤ A*(Fintype.card X)^q) →
      F ≤ (b*((n*w)*(n*w))^k*(n*w))^q*A := by
  obtain ⟨k,n,b,d,hn,est⟩ := torsion_count_of_law e law len norm
  refine ⟨k,n,b,d,hn,?_⟩
  intro X _ _ H tor w hw spell inside F q A roots
  let N := Fintype.card X
  let K := b*((n*w)*(n*w))^k*(n*w)
  let ok (P : List (Symbol G)) := Symbol.var false ∉ P ∧ 0<degree P ∧ degree P≤k ∧ WellNestedWordProblem.Exchange.Positive.cost len P ≤ d*(n*w+1)
  let h (P : List (Symbol G)) := ∑ x, hits (WellNestedWordProblem.Exchange.Mixed.read (value e (block hw spell x)) P=1)
  have pos : 0<N := Fintype.card_pos
  have tp (z : Fin (n*w) → X) := row_mem e H (Nat.mul_pos hn hw) hw (dvd_mul_left _ _) spell inside z n
  have count (M : Nat) (bnd : ∀ p, ok p → h p ≤ M) : N ≤ K * M := by
    apply est X w hw spell (fun z => ?_) M (fun p a b c d => bnd p ⟨a,b,c,d⟩)
    obtain ⟨t,ht,eq⟩ := (tor ⟨_,tp z⟩).exists_pow_eq_one
    exact ⟨t,ht,congrArg Subtype.val eq⟩
  have cap (p) : h p ≤ N := by
    have single (x : X) : hits (WellNestedWordProblem.Exchange.Mixed.read (value e (block hw spell x)) p=1) ≤ 1 := by
      unfold hits; split <;> omega
    simpa [h,N] using Finset.sum_le_sum (s:=Finset.univ) (fun x _ => single x)
  obtain ⟨P,⟨hp,lo,hi,cost⟩,lots⟩ := heavy ok h pos count cap
  have major : F * N^q ≤ (K^q*A)*N^q := calc
    _ ≤ F * (K*h P)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lots _)
    _ = K^q * (F*(h P)^q) := by rw [Nat.mul_pow]; ring
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (roots P hp lo hi cost)
  exact Nat.le_of_mul_le_mul_right major (Nat.pow_pos pos)

theorem sample_bound [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {word | value e word=1}) (len : G→Nat) (norm : ∀ u, len (value e u) ≤ u.length) :
    ∃ (k n b d : Nat) (_hn : 0<n), ∀ (X : Type) [Fintype X] [Nonempty X]
      (H : Subgroup G) (_tor : IsMulTorsion H) (w : Nat) (hw : 0<w) (spell : X → Fin w → T),
      (∀ x, value e (block hw spell x) ∈ H) →
      ∀ (F q A : Nat), (∀ P : List (Symbol G), Symbol.var false ∉ P → 0<degree P → degree P≤k →
        WellNestedWordProblem.Exchange.Positive.cost len P ≤ d*(n*w+1) → F * (∑ x, hits (WellNestedWordProblem.Exchange.Mixed.read (value e (block hw spell x)) P = 1))^q ≤ A*(Fintype.card X)^q) →
      F ≤ (b*((n*w)*(n*w))^k*(n*w))^q*A :=
  sample_bound_of_law e (WellNestedWordProblem.Exchange.TorsionRecord.torsion_record e wn) len norm

#print axioms sample_bound
end WellNestedWordProblem.Exchange.TorsionGrowth
