import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPhysicalSides
import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds

/-! A minimal Artin reading crosses each physical wall at most
once. The two sides defined by its voltage are convex. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L : Type} (E : L → L → Prop) (a : L) (q : Index E a)

private def physicalCount (g : Artin E) : Word L → ℕ
  | [] => 0
  | d::w => (open Classical in if crossesPhysical E a q d.1 d.2 g then 1 else 0) +
      physicalCount (g*letter E d) w

private theorem physical_count_append (g : Artin E) (u v : Word L) :
    physicalCount E a q g (u++v) = physicalCount E a q g u + physicalCount E a q (g*eval E u) v := by
  induction u generalizing g with
  | nil => simp [physicalCount]
  | cons d u ih =>
    simp only [List.cons_append,physicalCount,ih,cons_eval,mul_assoc,Nat.add_assoc]

private theorem physical_count_pos {g : Artin E} {w : Word L} (pos : 0 < physicalCount E a q g w) :
    ∃ (u : Word L) (s : Bool) (v : Word L), w = u++(a,s)::v ∧
      (QuotientGroup.mk (origin E a (g*eval E u) s) : Index E a) = q := by
  classical
  induction w generalizing g with
  | nil => exact (Nat.not_lt_zero _ pos).elim
  | cons d w ih =>
    obtain ⟨b,s⟩ := d
    by_cases hit : crossesPhysical E a q b s g
    · obtain ⟨rfl,where_⟩ := hit
      exact ⟨[],s,w,rfl,by simpa only [nil_eval,mul_one] using where_⟩
    · obtain ⟨u,t,v,read,where_⟩ := ih (g := g*letter E (b,s)) (by simpa [physicalCount,hit] using pos)
      refine ⟨(b,s)::u,t,v,congrArg ((b,s)::·) read,?_⟩
      simpa only [cons_eval,mul_assoc] using where_

private theorem short_physical_count (ir : ¬E a a) (g : Artin E) {w : Word L} (minimal : Minimal E w) :
    physicalCount E a q g w ≤ 1 := by
  classical
  induction w generalizing g with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    obtain ⟨b,s⟩ := d
    by_cases hit : crossesPhysical E a q b s g
    · have label := hit.1
      subst b
      have where_ := hit.2
      have zero : physicalCount E a q (g*letter E (a,s)) w = 0 := by
        by_contra n
        obtain ⟨u,t,v,read,later⟩ := physical_count_pos E a q (Nat.pos_of_ne_zero n)
        have short : Minimal E ((a,s)::(u++[(a,t)])) := by
          apply minimal_subword E [] ((a,s)::(u++[(a,t)])) v
          simpa only [read,List.nil_append,List.cons_append,List.append_assoc] using minimal
        exact (no_repeat E a ir g s t u short) (where_.trans later.symm)
      simp [physicalCount,hit,zero]
    · simpa [physicalCount,hit] using ih (g*letter E (b,s)) (tail_minimal E minimal)

private theorem side_of_small_count (g : Artin E) (w : Word L) (small : physicalCount E a q g w ≤ 1) :
    physicalSide E a q (g*eval E w) =
      if physicalCount E a q g w = 0 then physicalSide E a q g else !physicalSide E a q g := by
  classical
  induction w generalizing g with
  | nil => simp [physicalCount]
  | cons d w ih =>
    obtain ⟨b,s⟩ := d
    let x := g*letter E (b,s)
    have eq : g*eval E ((b,s)::w) = x*eval E w := by rw [cons_eval,mul_assoc]
    have front := physical_side_step E a q g b s
    change physicalSide E a q x = _ at front
    rw [eq]
    by_cases hit : crossesPhysical E a q b s g
    · have zero : physicalCount E a q x w = 0 := by
        simp only [physicalCount,hit,ite_true] at small
        change 1 + physicalCount E a q x w ≤ 1 at small
        omega
      have rear := ih x (by rw [zero]; exact Nat.zero_le _)
      rw [ite_eq_left zero,front,ite_eq_left hit] at rear
      simp [physicalCount,hit,show physicalCount E a q (g*letter E (b,s)) w = 0 from zero,rear]
    · have rear := ih x (by simpa [physicalCount,hit,x] using small)
      rw [front,ite_eq_right hit] at rear
      simpa [physicalCount,hit,x] using rear

theorem physical_side_convex (ir : ¬E a a) (s : Bool) :
    GateBridge.Convex (wordMetric E) {g | physicalSide E a q g = s} := by
  intro x x_side y y_side m between
  change physicalSide E a q x = s at x_side
  change physicalSide E a q y = s at y_side
  change physicalSide E a q m = s
  obtain ⟨u,u_read,u_min,u_len⟩ := geodesic_word E x m
  obtain ⟨v,v_read,_,v_len⟩ := geodesic_word E m y
  have whole : eval E (u++v) = x⁻¹*y := by
    rw [app_eval,u_read,v_read,mul_assoc,mul_inv_cancel_left]
  have short : Minimal E (u++v) :=
    optimal_of_length E _ (by rw [whole,List.length_append,u_len,v_len,between]; rfl)
  have end_ : x*eval E (u++v) = y := by rw [whole,mul_inv_cancel_left]
  have mid : x*eval E u = m := by rw [u_read,mul_inv_cancel_left]
  have small := short_physical_count E a q ir x short
  have same := side_of_small_count E a q x (u++v) small
  rw [end_,x_side,y_side] at same
  have none : physicalCount E a q x (u++v) = 0 := by
    by_contra nz
    rw [ite_eq_right nz] at same
    cases s <;> cases same
  rw [physical_count_append] at none
  have first : physicalCount E a q x u = 0 := by omega
  have before := side_of_small_count E a q x u (short_physical_count E a q ir x u_min)
  rw [mid,ite_eq_left first,x_side] at before
  exact before

theorem physical_separator_occurs_on_minimal (ir : ¬E a a) {g : Artin E} {w : Word L}
    (minimal : Minimal E w) (opposite : physicalSide E a q g ≠ physicalSide E a q (g*eval E w)) :
    ∃ (u : Word L) (s : Bool) (v : Word L), w = u++(a,s)::v ∧
      (QuotientGroup.mk (origin E a (g*eval E u) s) : Index E a) = q := by
  have signs := side_of_small_count E a q g w (short_physical_count E a q ir g minimal)
  by_cases zero : physicalCount E a q g w = 0
  · rw [ite_eq_left zero] at signs
    exact (opposite signs.symm).elim
  · exact physical_count_pos E a q (Nat.pos_of_ne_zero zero)

private def physicalCrossings (g : Artin E) : Word L → List (Index E a)
  | [] => []
  | d::w =>
    (open Classical in if d.1 = a then [QuotientGroup.mk (origin E a g d.2)] else []) ++
      physicalCrossings (g*letter E d) w

private theorem crossing_count (g : Artin E) (w : Word L) :
    open Classical in (physicalCrossings E a g w).count q = physicalCount E a q g w := by
  classical
  induction w generalizing g with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨b,s⟩ := d
    by_cases eq : b = a
    · by_cases hit : (QuotientGroup.mk (origin E a g s) : Index E a) = q <;>
        simp [physicalCrossings,physicalCount,crossesPhysical,eq,hit,ih,Nat.add_comm]
    · simp [physicalCrossings,physicalCount,crossesPhysical,eq,ih]

private theorem crossing_length [DecidableEq L] (g : Artin E) (w : Word L) :
    (physicalCrossings E a g w).length = (w.map Prod.fst).count a := by
  induction w generalizing g with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨b,s⟩ := d
    by_cases same : b = a <;> simp [physicalCrossings,same,ih,Nat.add_comm]

theorem minimal_physical_crossing_enumeration [DecidableEq L] (ir : ¬E a a)
    (g : Artin E) (w : Word L) (minimal : Minimal E w) :
    ∃ F : Finset (Index E a), F.card = (w.map Prod.fst).count a ∧
      ∀ q ∈ F, physicalSide E a q g ≠ physicalSide E a q (g*eval E w) := by
  classical
  let l := physicalCrossings E a g w
  have nodup : l.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro q
    rw [show l.count q = physicalCount E a q g w from crossing_count E a q g w]
    exact short_physical_count E a q ir g minimal
  refine ⟨l.toFinset,(List.toFinset_card_of_nodup nodup).trans (crossing_length E a g w),?_⟩
  intro q mem
  have pos : 0 < l.count q := List.count_pos_iff.mpr (List.mem_toFinset.mp mem)
  have nz : physicalCount E a q g w ≠ 0 :=
    Nat.ne_of_gt ((crossing_count E a q g w) ▸ pos)
  have step := side_of_small_count E a q g w (short_physical_count E a q ir g minimal)
  rw [step,ite_eq_right nz]
  cases physicalSide E a q g <;> decide

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.physical_side_convex
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.physical_separator_occurs_on_minimal

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.minimal_physical_crossing_enumeration
