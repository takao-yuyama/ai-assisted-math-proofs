import WNQuotientRepeatedRows
import WNQuotientPhysicalOverlay

/-! Split a mask on the full tagged tester into its forward rows. Two
fixed detector spellings survive every physical overlay. Thus the
ambient group equation tests the forward hybrid, independently of the
backward block produced by the same substitution. -/
namespace WellNestedWordProblem.Quotient.RowOverlay
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.RepeatedRows
open WellNestedWordProblem.Exchange.Positions (overlay)
open WellNestedWordProblem.Exchange.Word (overlay_append)
variable {U S H I X Y : Type} [Group H]

def slice (w:List Bool) (j l:Nat) := (w.drop (j*l)).take l

theorem size {bits:List Bool} {n l:Nat} (enough:n*l≤bits.length) (i:Fin n) :
    (slice bits i l).length=l := by
  have h := (Nat.mul_le_mul_right l i.isLt).trans enough
  simp [slice,Nat.succ_mul] at h ⊢
  omega

private theorem choose_map (fn:X→Y) (m:List Bool) (a b:List X) :
    overlay m (a.map fn) (b.map fn)=(overlay m a b).map fn := by
  induction m generalizing a b with
  | nil => rfl
  | cons c cs ih =>
    cases a with
    | nil => rfl
    | cons x xs =>
      cases b with
      | nil => rfl
      | cons y ys => cases c <;> exact congrArg (_::·) (ih xs ys)

private theorem choose_same (m:List Bool) (a:List X) (len:m.length=a.length) : overlay m a a=a := by
  induction m generalizing a with
  | nil => cases a <;> simp_all [overlay]
  | cons b m ih =>
    cases a with
    | nil => simp at len
    | cons x xs => cases b <;> exact congrArg (x::·) (ih xs (by simpa using len))

private theorem split {bits:List Bool} {u v u' v':List X} (len:u.length=v.length) (cap:u.length≤bits.length) :
    overlay bits (u++u') (v++v')=overlay (bits.take u.length) u v++overlay (bits.drop u.length) u' v' := by
  rw [←List.take_append_drop u.length bits,overlay_append _ _ _ _ _ _ (by simp [cap]) (by simp [cap,len.symm])]
  simp [cap]

theorem blocks (us vs:List (U×Bool)) (gate:List S) (bits:List Bool) (len:us.length=vs.length)
    (full:bits.length=(packed us gate).length) :
    let w := overlay bits (packed us gate) (packed vs gate)
    w.filterMap getU=(overlay (bits.take us.length) us vs).map Prod.fst ∧
    w.filterMap getL=gate ∧ w.filterMap getR=gate.reverse := by
  let forward_ (u:U×Bool) : Tag U S := .forward u.1 u.2
  let back_ (u:U×Bool) : Tag U S := .backward u.1
  let b := bits.drop us.length
  let c := b.drop gate.length
  let d := c.drop us.length
  have cap : bits.length=us.length+gate.length+us.length+gate.length := by simpa [packed,Nat.add_assoc] using full
  have bl : b.length=gate.length+us.length+gate.length := by simp [b,cap]; omega
  have cl : c.length=us.length+gate.length := by simp [c,bl]; omega
  have dl : d.length=gate.length := by simp [d,cl]
  have result : overlay bits (packed us gate) (packed vs gate) =
      (overlay (bits.take us.length) us vs).map forward_ ++ gate.map .leftGate ++
      (overlay (c.take us.length) us.reverse vs.reverse).map back_ ++ gate.reverse.map .rightGate := by
    simp only [packed]
    simp only [List.append_assoc]
    rw [split (by simpa using len) (by simp [cap]; omega)]
    simp only [List.length_map,choose_map]
    change _++overlay b (_++_) (_++_)=_
    rw [split (by rfl) (by simpa [bl])]
    simp only [List.length_map]
    rw [choose_same _ _ (by simp [bl])]
    change _++(_++overlay c (_++_) (_++_))=_
    rw [split (by simpa using len) (by simp [cl])]
    simp only [choose_map,List.length_map,List.length_reverse]
    rw [choose_same d _ (by simp [dl])]
  dsimp only
  rw [result]
  simp [forward_,back_,List.filterMap_map,Function.comp_def,getU,getL,getR]

theorem rowwise (l:Nat) (a b:Nat→List X) (bits:List Bool) (start count:Nat)
    (la:∀i,(a i).length=l) (lb:∀i,(b i).length=l) (room:(start+count)*l≤bits.length) :
    let is := List.range' start count
    overlay ((bits.drop (start*l)).take (count*l)) (is.flatMap a) (is.flatMap b)=
      is.flatMap (fun j=>overlay (slice bits j l) (a j) (b j)) := by
  induction count generalizing start with
  | zero => simp [overlay]
  | succ c ih =>
    dsimp only
    rw [List.range'_succ, List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]
    have cap : (start+1)*l≤bits.length := by
      exact (Nat.mul_le_mul_right l (by omega : start+1 ≤ start+(c+1))).trans room
    have len : ((bits.drop (start*l)).take l).length=l := by
      simp [Nat.succ_mul] at cap; simp; omega
    have wc : ((bits.drop (start*l)).take ((c+1)*l)).length=(c+1)*l := by
      rw [List.length_take,List.length_drop,Nat.min_eq_left]; rw [Nat.add_mul] at room; omega
    rw [split ((la start).trans (lb start).symm) (by rw [la,wc,Nat.succ_mul]; omega)]
    have lower (z:Nat) : min l ((z+1)*l)=l := Nat.min_eq_left (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
    simp only [la,List.take_take,lower,List.drop_take,List.drop_drop]
    have next : l+start*l=(start+1)*l := by ring
    have more : (c+1)*l-l=c*l := by rw [Nat.succ_mul]; omega
    simp only [more]
    rw [show start*l+l=(start+1)*l by ring,ih (start+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room)]
    rfl

#print axioms blocks
#print axioms rowwise
end WellNestedWordProblem.Quotient.RowOverlay
