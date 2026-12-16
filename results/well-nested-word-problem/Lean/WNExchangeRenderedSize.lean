import WNExchangeRenderedFamily
import WNExchangeCompiledExpansion

/-! Exact terminal length and value of the grammar's marked words. Uniform
padded letter spellings make their lengths affine in the spelling radius,
with constants depending only on the fixed signed expansion. -/
namespace WellNestedWordProblem.Exchange.RenderedSize
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.RootRendering WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.SpelledExpansion
open WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.CompiledExpansion
open WellNestedWordProblem.Exchange.Mixed (signed)
variable {d : Nat} {sg : Fin d→Bool} {g : Grid d sg} {T G : Type} [Group G]

def units (g : Grid d sg) (k : Key g) :=
  (g.render.before k).countP Option.isSome + 1 + (g.render.after_ k).countP Option.isSome + if k=g.last then 1 else 0

def lengthAt (g : Grid d sg) (w : Nat) := (keys g).length + ((keys g).map (units g)).sum*w

omit [Group G] in
theorem literal_size (spell : Aux g→List T) (w : Nat) (fixed : ∀p,(spell p).length=w) (xs : List (Fixed d (Row g))) :
    (xs.flatMap (constants spell [])).length=xs.countP Option.isSome*w := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases a <;> simp [constants,fixed,List.countP_cons,ih,Nat.add_mul,Nat.add_comm]

omit [Group G] in
theorem width (g : Grid d sg) (w : Nat) (sp : Aux g→List T) (cs : Row g→Bool→Col g→List T) (ex : List T)
    (uniform : ∀p,(sp p).length=w) (cell : ∀i b c,(cs i b c).length=w) (tail : ex.length=w) (k : Key g) :
    (payload g sp cs ex k).length=units g k*w := by
  cases h : decide (k=g.last)
  · have ne : k≠g.last := of_decide_eq_false h
    simp [payload,WellNestedWordProblem.Exchange.FrameRecord.payload,WellNestedWordProblem.Exchange.FramedOverlay.frame,left,right,rowCells,
      literal_size sp w uniform,cell,units,ne,Nat.add_mul,Nat.add_assoc]
  · have eq := of_decide_eq_true h
    simp [payload,WellNestedWordProblem.Exchange.FrameRecord.payload,WellNestedWordProblem.Exchange.FramedOverlay.frame,left,right,rowCells,
      literal_size sp w uniform,cell,units,eq,tail,Nat.add_mul,Nat.add_assoc]

omit [Group G] in
theorem marked_size (g : Grid d sg) (w : Nat) (mark : T) (sp : Aux g→List T) (cs : Row g→Bool→Col g→List T) (ex : List T)
    (uniform : ∀p,(sp p).length=w) (cell : ∀i b c,(cs i b c).length=w) (tail : ex.length=w) :
    ((keys g).flatMap (fun k => markCell mark (payload g sp cs ex k))).length=lengthAt g w := by
  rw [WellNestedWordProblem.Exchange.PhysicalCut.marked_length]
  unfold lengthAt
  congr 1
  generalize keys g = ks
  induction ks with
  | nil => simp
  | cons k ks ih => simp [width g w sp cs ex uniform cell tail,ih,Nat.add_mul]

theorem unsigned (e : T→G) (mark : T) (one : e mark=1) {K : Type} (ks : List K) (data : K→List T) :
    WellNestedWordProblem.Exchange.Word.value e ((ks.flatMap (fun k => markCell mark (data k))).map Prod.fst)=WellNestedWordProblem.Exchange.Word.value e (ks.flatMap data) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simpa [WellNestedWordProblem.Exchange.Word.value,markCell,one,Function.comp_def] using congrArg (WellNestedWordProblem.Exchange.Word.value e (data k)*·) ih

theorem accepted (g : Grid d sg) (e : T→G) (mark : T) (one : e mark=1) (sp : Aux g→List T)
    (cs : Row g→Bool→Col g→List T) (ex : List T) (a : Col g→G) (ops : List (Fin d)→Op d G)
    (sign : ∀p,(ops p).sign=sg)
    (aux : ∀p,(∀i,p.1≠Slot.row i) → WellNestedWordProblem.Exchange.Word.value e (sp p)=signed p.2 (supply ops (fun _ => ((List.finRange g.m).map a).prod) p.1))
    (cell : ∀i b c,WellNestedWordProblem.Exchange.Word.value e (cs i b c)=signed b (a c))
    (fixed : ∀p,(ops p).apply (fun _ => ((List.finRange g.m).map a).prod)=((List.finRange g.m).map a).prod)
    (null : ((List.finRange g.m).map a).prod * WellNestedWordProblem.Exchange.Word.value e ex=1) :
    WellNestedWordProblem.Exchange.Word.value e (((keys g).flatMap (fun k => markCell mark (payload g sp cs ex k))).map Prod.fst)=1 := by
  rw [unsigned e mark one]
  have h := g.render.reads T G e ops sign sp cs (fun _ => a) aux cell
  rw [g.aligned,uniform _ _ _ fixed] at h
  change WellNestedWordProblem.Exchange.Word.value e ((g.prior++[g.last]).flatMap (WellNestedWordProblem.Exchange.FramedOverlay.frame (left g sp) (rowCells g cs) (right g sp)))=_ at h
  rw [keys,payload,WellNestedWordProblem.Exchange.FrameRecord.assembled g.prior g.last g.fresh,WellNestedWordProblem.Exchange.Word.value_append,h]
  exact null

#print axioms marked_size
#print axioms accepted
end WellNestedWordProblem.Exchange.RenderedSize
