import WNExchangeTorsionEquation

/-! A polynomial-size cover of torsion samples by fibers of bounded-degree
positive one-variable equations. The number of code positions is independent
of the order of the sampled elements. -/
namespace WellNestedWordProblem.Exchange.TorsionCover
open WellNestedWordProblem.Exchange.Period WellNestedWordProblem.Exchange.PeriodicCells WellNestedWordProblem.Exchange.TorsionRecord WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.ThreeTree.Grammar WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.TorsionEquation
open WellNestedWordProblem.ThreeTree (nsum nsum_cons)
open WellNestedWordProblem.WellNestedInsertion
variable {X T G : Type} [Group G] {R w k : Nat}

abbrev Record (n k R : Nat) := Key n k R × Fin R

def Active (bank : List (Context (T×Bool))) (w : Nat) (r : Record bank.length k R) :=
  let spans := (holes bank[r.1.1]).map (spanOf r.1.2)
  0 < (spans.flatMap (heads R w)).count r.2.val ∧ (spans.flatMap (heads R w)).count r.2.val ≤ k ∧
  ∀ p∈spans, column R w p.1 ≠ r.2.val ∧ column R w (p.1+p.2) ≠ r.2.val

def UnitRecord (e : T → G) (bank : List (Context (T×Bool))) (hr : 0<R) (hw : 0<w)
    (spell : X → Fin w → T) (r : Record bank.length k R) (z : Fin R → X) :=
  value e ((plug bank[r.1.1] (pieces hr (tagged hw hr spell z) r.1.2)).map Prod.fst)=1

private theorem block_mass (hw : 0<w) (f : Nat → T) (a : Nat) (mark : T→Nat)
    (norm : ∀ i, mark (f i) = if i%w=0 then 1 else 0) (aligned : a%w=0) :
    nsum (segment f a w) mark = 1 := by
  have later (n p : Nat) (pos : 0<p) (last : p+n ≤ w) : nsum (segment f (a+p) n) mark = 0 := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      have h : (a+p)%w = p := by rw [Nat.add_mod,aligned,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
      have rest := ih (p+1) (by omega) (by omega)
      simp [WellNestedWordProblem.Exchange.Period.segment,nsum_cons,norm,h,Nat.ne_of_gt pos]
      simpa [Nat.add_assoc] using rest
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have first := later v 1 (by omega) (by omega)
  conv_lhs => arg 1; rw [hv, WellNestedWordProblem.Exchange.Period.segment]
  simp [nsum_cons,norm,aligned,first]

theorem mass (hw : 0<w) (f : Nat → T) (mark : T→Nat)
    (norm : ∀ i, mark (f i) = if i%w=0 then 1 else 0) (n : Nat) :
    nsum (segment f 0 (n*w)) mark = n := by
  induction n with
  | zero => simp [WellNestedWordProblem.Exchange.Period.segment]
  | succ n ih =>
    rw [Nat.succ_mul,segment_add,nsum_append,ih,Nat.zero_add,block_mass hw f (n*w) mark norm (by simp)]

theorem fibers (e : T→G) (len : G→Nat) (norm : ∀ u, len (value e u) ≤ u.length) (bank : List (Context (T×Bool))) (hr : 0<R) (hw : 0<w)
    (align : w∣R) (spell : X → Fin w → T) (r : Record bank.length k R) (good : Active bank w r) (z : Fin R → X) :
    ∃ P : List (Symbol G), Symbol.var false ∉ P ∧ 0<degree P ∧ degree P ≤ k ∧
      WellNestedWordProblem.Exchange.Positive.cost len P ≤ (bank[r.1.1]).length*(R+1) ∧
      ∀ x, UnitRecord e bank hr hw spell r (Function.update z r.2 x) ↔
        WellNestedWordProblem.Exchange.Mixed.read (value e (block hw spell x)) P=1 := by
  obtain ⟨low,top,away⟩ := good
  obtain ⟨P,pos,deg,budget,eq⟩ := equation e len norm hr hw align spell z r.2 bank[r.1.1] r.1.2
    (fun j hj => away _ (List.mem_map.mpr ⟨j,hj,rfl⟩))
  exact ⟨P,pos,deg ▸ low,deg ▸ top,budget,fun x => by rw [eq]; rfl⟩

/-- The group elements denoted by the sampled row words have finite order.
A single grammar bank works for every width and every finite sample space. -/
theorem cover_of_law [Finite T] [Nonempty T] (e : T → G)
    (law : WellNestedWordProblem.Exchange.TorsionRecord.TorsionRecordLaw e) :
    ∃ (k n : Nat) (bank : List (Context (T×Bool))) (hn : 0<n),
    ∀ (X : Type) (w : Nat) (hw : 0<w), let R := n*w
      ∀ (spell : X → Fin w → T) (z : Fin R → X),
      let hr : 0<R := Nat.mul_pos hn hw
      (∃ t : Nat, 0<t ∧ value e ((segment (periodic hr (tagged hw hr spell z)) 0 R).map Prod.fst)^t=1) →
      ∃ r : Record bank.length k R, Active bank w r ∧ UnitRecord e bank hr hw spell r z := by
  obtain ⟨k,B,bank,choose⟩ := record_isolation_of_law e law
  let n := k+B*(k*(2*k))+1
  have hn : 0<n := Nat.zero_lt_succ _
  refine ⟨k,n,bank,hn,?_⟩
  intro X w hw R spell z hr tor
  have align : w∣R := by dsimp [R]; exact dvd_mul_left _ _
  let mark (a : T×Bool) := if a.2 then 1 else 0
  have ms := mass hw (periodic hr (tagged hw hr spell z)) mark (fun i => by simp [mark,stream hw hr align]) n
  obtain ⟨entry,c,_,_,unit,hc,low,top,away⟩ := choose hr hw align (letters hr hw spell z) tor (ms ▸ Nat.lt_succ_self _)
  exact ⟨(entry,⟨c,hc⟩),⟨low,top,away⟩,unit⟩

theorem cover [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w=1}) :
    ∃ (k n : Nat) (bank : List (Context (T×Bool))) (hn : 0<n),
    ∀ (X : Type) (w : Nat) (hw : 0<w), let R := n*w
      ∀ (spell : X → Fin w → T) (z : Fin R → X),
      let hr : 0<R := Nat.mul_pos hn hw
      (∃ t : Nat, 0<t ∧ value e ((segment (periodic hr (tagged hw hr spell z)) 0 R).map Prod.fst)^t=1) →
      ∃ r : Record bank.length k R, Active bank w r ∧ UnitRecord e bank hr hw spell r z :=
  cover_of_law e (WellNestedWordProblem.Exchange.TorsionRecord.torsion_record e wn)

#print axioms cover
#print axioms fibers
end WellNestedWordProblem.Exchange.TorsionCover
