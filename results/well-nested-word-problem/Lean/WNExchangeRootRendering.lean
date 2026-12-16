import WNExchangeContextOrder
import WNExchangeFrameRecord
import Mathlib.Logic.Encodable.Basic

/-! One grammar grid and its auxiliary spelling frames evaluate the root for
every independently selected row value, at every choice of auxiliary data. -/
namespace WellNestedWordProblem.Exchange.RootRendering
open WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.SpelledExpansion WellNestedWordProblem.Exchange.ContextOrder WellNestedWordProblem.Exchange.RowOrder WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.Minority
open WellNestedWordProblem.Exchange.Mixed (signed)
open WellNestedWordProblem.Exchange.WordFrames (frames)
open WellNestedWordProblem.Exchange.FramedOverlay (frame)
open WellNestedWordProblem.Exchange.Cells (route)
variable {R C T G : Type} [Group G] {d s : Nat}

def code [Encodable R] [Encodable C] (i : R) (b : Bool) (c : C) := Encodable.encode (i,b,c)
def stored [Encodable R] [Encodable C] (lit : R→Bool→C→List T) (n : Nat) : List T :=
  match Encodable.decode (α:=R×Bool×C) n with | none => [] | some (i,b,c) => lit i b c

@[simp] theorem fetched [Encodable R] [Encodable C] (lit : R→Bool→C→List T) (i : R) (b : Bool) (c : C) :
    stored lit (code i b c)=lit i b c := by simp [stored,code]

structure Rendering (s m d : Nat) (tree : Tree d (Fin (s+1))) (sg : Fin d→Bool) where
  orientation : Fin (s+1)→Bool
  before : Fin (s+1)×Fin m→List (Fixed d (Fin (s+1)))
  after_ : Fin (s+1)×Fin m→List (Fixed d (Fin (s+1)))
  reads : ∀ (T G : Type) [Group G] (e : T→G) (ops : List (Fin d)→ Op d G), (∀p,(ops p).sign=sg) →
    ∀ (spell : Slot d (Fin (s+1))×Bool→List T) (cell : Fin (s+1)→Bool→Fin m→List T) (g : Fin (s+1)→Fin m→G),
    (∀ p,(∀ i,p.1≠Slot.row i) → WellNestedWordProblem.Exchange.Word.value e (spell p)=signed p.2 (supply ops (fun i => ((List.finRange m).map (g i)).prod) p.1)) →
    (∀ i b c, WellNestedWordProblem.Exchange.Word.value e (cell i b c)=signed b (g i c)) →
    let keys := route (List.finRange (s+1)) (fun i => order (orientation i) (List.finRange m))
    let lit := constants spell []
    WellNestedWordProblem.Exchange.Word.value e (keys.flatMap (frame (fun k => (before k).flatMap lit)
        (fun k => cell k.1 (orientation k.1) k.2) (fun k => (after_ k).flatMap lit))) =
      evaluate ops (fun i => ((List.finRange m).map (g i)).prod) tree

theorem exists_rendering (tree : Tree d (Fin (s+1))) (sg : Fin d→Bool) (m : Nat) (hm : 0<m)
    (ordered : rows (emit (fun _ => sg) tree)=List.finRange (s+1)) :
    Nonempty (Rendering s m d tree sg) := by
  let w := emit (fun _ => sg) tree
  have nd : (rows w).Nodup := ordered ▸ List.nodup_finRange _
  obtain ⟨sgn,ordered'⟩ := order_holes (C:=Fin m) w nd
  let ord (i : Fin (s+1)) := order (sgn i) (List.finRange m)
  let keys := route (List.finRange (s+1)) ord
  let ctx := stem (List.finRange m) code w
  have order' : WellNestedWordProblem.ThreeTree.Grammar.holes ctx=keys.map (fun k => code k.1 (sgn k.1) k.2) := by
    simpa only [w,ordered,keys,ord,ctx] using ordered' (List.finRange m) code
  have perms (i : Fin (s+1)) : (ord i).Perm (List.finRange m) := by cases h : sgn i <;> simp [ord,order,h]
  have nd' : keys.Nodup := WellNestedWordProblem.Exchange.Cells.route_nodup _ _ (List.nodup_finRange _) (fun i _ => (perms i).nodup_iff.mpr (List.nodup_finRange _))
  have size : keys.length=(s+1)*m := by simpa [keys] using WellNestedWordProblem.Exchange.Cells.route_length (List.finRange (s+1)) ord m (fun i => (perms i).length_eq.trans List.length_finRange)
  have ne : keys≠[] := by intro eq; have h := Nat.mul_pos (Nat.succ_pos s) hm; rw [←size,eq] at h; exact (Nat.lt_irrefl _) h
  obtain ⟨pre,post,assembled⟩ := frames keys nd' ne _ ctx order'
  refine ⟨⟨sgn,pre,post,?_⟩⟩
  intro T G _ e ops signs spell cell g aux vals K lit
  have shape : (fun p => (ops p).sign)=(fun _ => sg) := funext signs
  have eval := evaluate_rows e (List.finRange m) g code (stored cell) ops tree spell aux (fun i b c _ => by simpa using vals i b c)
  rw [shape] at eval
  rw [assembled T (constants spell []) (stored cell)] at eval
  change WellNestedWordProblem.Exchange.Word.value e (K.flatMap (fun k => (pre k).flatMap lit ++ cell k.1 (sgn k.1) k.2 ++ (post k).flatMap lit)) = _
  simpa only [fetched,lit,K,keys,ord,List.append_assoc] using eval

#print axioms exists_rendering
end WellNestedWordProblem.Exchange.RootRendering
