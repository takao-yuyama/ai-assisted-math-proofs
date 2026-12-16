import WNExchangeTorsionRecord
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Nodup

/-! One complete positive cell type, avoiding both ends of all components,
in a period-relative torsion record. -/
namespace WellNestedWordProblem.Exchange.PeriodicCells
open WellNestedWordProblem.Exchange.Period WellNestedWordProblem.Exchange.TorsionRecord
open WellNestedWordProblem.ThreeTree (nsum)
open WellNestedWordProblem.ThreeTree.Grammar

abbrev Span := Nat × Nat

def base (w n : Nat) := n/w*w
def column (R w n : Nat) := base w n % R

def heads (R w : Nat) (p : Span) :=
  ((List.range' p.1 p.2).filter (fun i => i%w==0)).map (fun i => i%R)

theorem no_repeats {R w : Nat} (p : Span) (short : p.2 ≤ R) : (heads R w p).Nodup := by
  apply List.Nodup.map_on _ ((List.nodup_range' (s:=p.1) (n:=p.2) 1).filter _)
  intro x hx y hy eq
  obtain ⟨i,hi,ex⟩ := List.mem_range'.mp (List.mem_filter.mp hx).1
  obtain ⟨j,hj,ey⟩ := List.mem_range'.mp (List.mem_filter.mp hy).1
  simp only [Nat.one_mul] at ex ey
  subst x; subst y
  have h : i ≡ j [MOD R] := Nat.ModEq.add_left_cancel' p.1 eq
  have e : i=j := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (hi.trans_le short),Nat.mod_eq_of_lt (hj.trans_le short)] using h
  rw [e]

/-- Keeping the target distinct from the two boundary columns suffices even
if a component begins or ends strictly inside a cell. -/
theorem uncut {R w a l i c : Nat} (hw : 0<w) (hl : a≤i) (hu : i<a+l)
    (hit : column R w i=c) (enter : column R w a≠c) (leave : column R w (a+l)≠c) :
    a ≤ base w i ∧ base w i+w ≤ a+l := by
  have first : a/w < i/w := lt_of_le_of_ne (Nat.div_le_div_right hl) (fun eq =>
    enter (by simpa [column,base,eq] using hit))
  have last : i/w < (a+l)/w := lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_of_lt hu)) (fun eq =>
    leave (by simpa [column,base,eq] using hit))
  constructor
  · exact Nat.le_trans (Nat.le_of_lt (by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ a hw :
      a < (a/w+1)*w)) (Nat.mul_le_mul_right w first)
  · change i/w*w+w ≤ _
    rw [←Nat.succ_mul]
    exact (Nat.mul_le_mul_right w last).trans (Nat.div_mul_le_self _ _)

theorem marked (R w : Nat) (p : Span) {T : Type} (f : Nat → T) (mark : T → Nat)
    (one : ∀ i, mark (f i) = if i%w=0 then 1 else 0) :
    nsum (segment f p.1 p.2) mark = (heads R w p).length := by
  obtain ⟨a,n⟩ := p
  induction n generalizing a with
  | zero => simp [WellNestedWordProblem.Exchange.Period.segment,heads,List.range']
  | succ n ih =>
    simp only [WellNestedWordProblem.Exchange.Period.segment,WellNestedWordProblem.ThreeTree.nsum_cons,one,heads,List.range'_succ,
      List.length_map, ←List.countP_eq_length_filter, List.countP_cons] at ih ⊢
    simp only [beq_iff_eq]
    rw [ih]
    split <;> simp_all [Nat.add_comm]

/-- At least one column occurs positively, at most once per component, and
none of its appearances is cut by any component boundary. -/
theorem isolate {R w k : Nat} (hw : 0<w) (spans : List Span)
    (size : spans.length ≤ k) (short : ∀ p∈spans, p.2 ≤ R)
    (plenty : k*(2*k) < (spans.flatMap (heads R w)).length) :
    ∃ c, 0 < (spans.flatMap (heads R w)).count c ∧
      (spans.flatMap (heads R w)).count c ≤ k ∧ c<R ∧
      ∀ p∈spans, (column R w p.1 ≠ c ∧ column R w (p.1+p.2) ≠ c) ∧
        ∀ i, p.1≤i → i<p.1+p.2 → column R w i=c →
          p.1≤base w i ∧ base w i+w≤p.1+p.2 := by
  let ends (p : Span) := [column R w p.1,column R w (p.1+p.2)]
  let bad := spans.flatMap ends
  have nb : bad.length = spans.length*2 := by
    simp [bad,ends,List.length_flatMap]
  have actual : ∃ c ∈ spans.flatMap (heads R w), c ∉ bad := by
    by_contra! all
    have each (p : Span) (hp : p∈spans) : (heads R w p).length ≤ bad.length :=
      (no_repeats p (short _ hp)).length_le_of_subset (fun i hi => all i (List.mem_flatMap.mpr ⟨p,hp,hi⟩))
    have upper := WellNestedWordProblem.ThreeTree.nsum_le spans (g:=fun _ => bad.length) each
    rw [WellNestedWordProblem.ThreeTree.nsum_const,nb] at upper
    have total : (spans.flatMap (heads R w)).length ≤ k*(2*k) := by
      rw [List.length_flatMap]
      exact upper.trans (Nat.mul_le_mul size (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ size))
    exact (Nat.not_lt_of_ge total) plenty
  obtain ⟨c,hc,avoid⟩ := actual
  have cap (ps : List Span) (sub : ps ⊆ spans) : (ps.flatMap (heads R w)).count c ≤ ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have tiny := List.nodup_iff_count_le_one.mp (no_repeats (w:=w) p (short _ (sub (by simp)))) c
      have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.flatMap_cons,List.count_append,List.length_cons]; omega
  have radius : c<R := by
    obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,hj,_⟩ := List.mem_range'.mp (List.mem_filter.mp ha).1
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt (hj.trans_le (short p hp)))
  refine ⟨c,List.count_pos_iff.mpr hc,(cap _ (fun _ h => h)).trans size,radius,?_⟩
  intro p hp
  have clear (i) (hi : i∈ends p) : i ≠ c := fun e => avoid (e ▸ List.mem_flatMap.mpr ⟨p,hp,hi⟩)
  have first := clear _ (by simp [ends] : column R w p.1 ∈ ends p)
  have last := clear _ (by simp [ends] : column R w (p.1+p.2) ∈ ends p)
  exact ⟨⟨first,last⟩,fun _ hl hu hit => uncut hw hl hu hit first last⟩

def spanOf {k R : Nat} (code : Fin k → Fin R × Fin R) (j : Nat) : Span :=
  if h : j<k then ((code ⟨j,h⟩).1.val,(code ⟨j,h⟩).2.val) else (0,0)

theorem pieces_eq {T : Type} {k R : Nat} (hr : 0<R) (r : Fin R → T)
    (code : Fin k → Fin R × Fin R) (j : Nat) :
    pieces hr r code j = segment (periodic hr r) (spanOf code j).1 (spanOf code j).2 := by
  by_cases h : j<k <;> simp [pieces,spanOf,h,WellNestedWordProblem.Exchange.Period.segment]

theorem record_isolation_of_law {T G : Type} [Group G] [Finite T] [Nonempty T] (e : T → G)
    (law : WellNestedWordProblem.Exchange.TorsionRecord.TorsionRecordLaw e) :
    ∃ (k B : Nat) (bank : List (Context (T×Bool))),
    ∀ {R w : Nat} (hr : 0<R) (hw : 0<w) (aligned : w ∣ R) (letters : Fin R → T),
    let tagged := fun i : Fin R => (letters i,i.val%w==0)
    let row := segment (periodic hr tagged) 0 R
    let mark := fun a : T×Bool => if a.2 then 1 else 0
    (∃ t : Nat, 0<t ∧ WellNestedWordProblem.Exchange.Word.value e (row.map Prod.fst)^t = 1) →
    k+B*(k*(2*k)) < nsum row mark →
    ∃ (entry : Key bank.length k R) (c : Nat),
      let ctx := bank[entry.1]
      let data := entry.2
      let live := (holes ctx).map (spanOf data)
      (holes ctx).Nodup ∧ (∀ j∈holes ctx,j<k) ∧
      WellNestedWordProblem.Exchange.Word.value e ((plug ctx (pieces hr tagged data)).map Prod.fst) = 1 ∧
      c<R ∧ 0 < (live.flatMap (heads R w)).count c ∧ (live.flatMap (heads R w)).count c ≤ k ∧
      ∀ p∈live, column R w p.1 ≠ c ∧ column R w (p.1+p.2) ≠ c := by
  obtain ⟨k,B,bank,data⟩ := law
  refine ⟨k,B,bank,?_⟩
  intro R w hr hw aligned letters tagged row mark torsion enough
  obtain ⟨entry,nd,bounded,unit,many,_⟩ := data hr tagged (k*(2*k)) torsion (Nat.zero_lt_of_lt enough) enough
  let ctx := bank[entry.1]
  let spans := (holes ctx).map (spanOf entry.2)
  have marks (i : Nat) : mark (periodic hr tagged i) = if i%w=0 then 1 else 0 := by
    simp [mark,periodic,tagged,Nat.mod_mod_of_dvd i aligned]
  have count : markWeight mark ctx (pieces hr tagged entry.2) = (spans.flatMap (heads R w)).length := by
    unfold markWeight
    simp only [spans,WellNestedWordProblem.ThreeTree.nsum,List.length_flatMap,List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro j _
    rw [pieces_eq]
    exact marked _ _ _ _ _ marks
  have sz : spans.length ≤ k := by simpa [spans,ctx] using hole_bound _ nd bounded
  have short (p : Span) (hp : p∈spans) : p.2 ≤ R := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    simp [spanOf,bounded j hj,Nat.le_of_lt (entry.2 ⟨j,bounded j hj⟩).2.isLt]
  obtain ⟨c,low,lim,radius,avoid⟩ := isolate hw spans sz short (count ▸ many)
  exact ⟨entry,c,nd,bounded,unit,radius,low,lim,fun p hp => (avoid p hp).1⟩

theorem record_isolation {T G : Type} [Group G] [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) :
    ∃ (k B : Nat) (bank : List (Context (T×Bool))),
    ∀ {R w : Nat} (hr : 0<R) (hw : 0<w) (aligned : w ∣ R) (letters : Fin R → T),
    let tagged := fun i : Fin R => (letters i,i.val%w==0)
    let row := segment (periodic hr tagged) 0 R
    let mark := fun a : T×Bool => if a.2 then 1 else 0
    (∃ t : Nat, 0<t ∧ WellNestedWordProblem.Exchange.Word.value e (row.map Prod.fst)^t = 1) →
    k+B*(k*(2*k)) < nsum row mark →
    ∃ (entry : Key bank.length k R) (c : Nat),
      let ctx := bank[entry.1]
      let data := entry.2
      let live := (holes ctx).map (spanOf data)
      (holes ctx).Nodup ∧ (∀ j∈holes ctx,j<k) ∧
      WellNestedWordProblem.Exchange.Word.value e ((plug ctx (pieces hr tagged data)).map Prod.fst) = 1 ∧
      c<R ∧ 0 < (live.flatMap (heads R w)).count c ∧ (live.flatMap (heads R w)).count c ≤ k ∧
      ∀ p∈live, column R w p.1 ≠ c ∧ column R w (p.1+p.2) ≠ c :=
  record_isolation_of_law e (WellNestedWordProblem.Exchange.TorsionRecord.torsion_record e wn)

#print axioms record_isolation
#print axioms isolate
end WellNestedWordProblem.Exchange.PeriodicCells
