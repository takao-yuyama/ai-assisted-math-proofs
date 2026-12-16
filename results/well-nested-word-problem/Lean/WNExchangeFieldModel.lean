import WNExchangeGrammarCorners
import WNExchangeNodeFields
import WNExchangeRenderedSize

/-! Separate a sample into its original coefficients, independent column
donors, and one independent pair of auxiliaries per actual tree node. The
successful sample condition mentions only the uniform substitutions used
when constructing the grammar words. -/
namespace WellNestedWordProblem.Exchange.FieldModel
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.GrammarCorners WellNestedWordProblem.Exchange.NodeFields WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Expand
open WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.ColoredRecord
variable {d B : Nat} {sg : Fin d→Bool} {g : Grid d sg} {G T H X Y : Type} [Group G]

abbrev Node (g : Grid d sg) := Address g.tree
abbrev Sample (g : Grid d sg) (H X Y : Type) := H×(Col g→X)×(Node g→Y)

structure Model (g : Grid d sg) (G T H X Y : Type) where
  coeff : H→Fin d→G
  change : Col g→X→G
  aux : Node g→Y→G×G
  letters : H→(Node g→Y)→Aux g→List T
  cell : Col g→X→Bool→List T
  tail : H→(Col g→X)→List T

def operations (M : Model g G T H X Y) (h : H) (n : Node g→Y) (p : List (Fin d)) : Op d G :=
  let uv := lookup g.tree (fun m => M.aux m (n m)) (1,1) p
  ⟨uv.1,uv.2,M.coeff h,sg⟩

def row (M : Model g G T H X Y) (z : Col g→X) (j : Col g) := M.change j (z j)

def Good (M : Model g G T H X Y) (e : T→G) (t : Sample g H X Y) :=
  (∀ p,(operations M t.1 t.2.2 p).apply (fun _ => product (row M t.2.1))=product (row M t.2.1)) ∧
  product (row M t.2.1) * WellNestedWordProblem.Exchange.Word.value e (M.tail t.1 t.2.1)=1

structure Spelling (M : Model g G T H X Y) (e : T→G) (w : Nat) : Prop where
  aux : ∀ h n p,(∀i,p.1≠Slot.row i) → WellNestedWordProblem.Exchange.Word.value e (M.letters h n p)=signed p.2
    (supply (operations M h n) (fun _ => 1) p.1)
  cell : ∀ j z b,WellNestedWordProblem.Exchange.Word.value e (M.cell j z b)=signed b (M.change j z)
  length_aux : ∀h n p,(M.letters h n p).length=w
  length_cell : ∀j z b,(M.cell j z b).length=w
  length_tail : ∀h c,(M.tail h c).length=w

abbrev Index (M : Model g G T H X Y) (e : T→G) := {z : Sample g H X Y // Good M e z}

def sp (M : Model g G T H X Y) (e : T→G) (x : Index M e) := M.letters x.1.1 x.1.2.2
def cs (M : Model g G T H X Y) (e : T→G) (x : Index M e) (_ : Row g) (b : Bool) (c : Col g) :=
  M.cell c (x.1.2.1 c) b
def ex (M : Model g G T H X Y) (e : T→G) (x : Index M e) := M.tail x.1.1 x.1.2.1

theorem accepted (M : Model g G T H X Y) (e : T→G) (mark : T) (one : e mark=1) {w : Nat}
    (spell : Spelling M e w) (x : Index M e) :
    WellNestedWordProblem.Exchange.Word.value e (((keys g).flatMap (fun k => WellNestedWordProblem.Exchange.Cells.markCell mark
      (payload g (sp M e x) (cs M e x) (ex M e x) k))).map Prod.fst)=1 := by
  apply WellNestedWordProblem.Exchange.RenderedSize.accepted g e mark one _ _ _ (row M x.1.2.1) (operations M x.1.1 x.1.2.2)
    (fun _ => rfl) _ (fun _ b c => spell.cell c _ b) x.2.1 x.2.2
  intro p nonrow
  have h := spell.aux x.1.1 x.1.2.2 p nonrow
  rcases p with ⟨p,b⟩; cases p with
  | row i => exact False.elim (nonrow i rfl)
  | left i | right i | coefficient i j => exact h

theorem pair (M : Model g G T H X Y) (e : T→G) {w : Nat} (spell : Spelling M e w) [Fintype (Index M e)]
    {mark : T} {wt : Index M e→ℝ} (R : Record g e mark (sp M e) (cs M e) (ex M e) wt B)
    (h : H) (n : Node g→Y) (a b : Col g→X) (ga : Good M e (h,a,n)) (gb : Good M e (h,b,n))
    (ok₀ : ⟨(h,a,n),ga⟩∈R.event) (ok₁ : ⟨(h,b,n),gb⟩∈R.event)
    (outside : ∀j,j≠R.column → a j=b j) :
    Pair R ⟨(h,a,n),ga⟩ ⟨(h,b,n),gb⟩ (operations M h n) (row M a) (row M b) where
  base := ok₀
  donor := ok₁
  common := rfl
  elsewhere k ne := by simp only [rowCells,cs,outside _ ne]
  last_size := (spell.length_cell _ _ _).trans (spell.length_cell _ _ _).symm
  signs _ := rfl
  auxiliary p neq := spell.aux h n p neq
  original _ b c := spell.cell c _ b
  alternate _ b c := spell.cell c _ b
  fixed_base := ga.1
  fixed_new := gb.1

theorem ops_outside (M : Model g G T H X Y) (h : H) (p : Node g) (n n' : Node g→Y)
    (common : ∀q,q≠p → n q=n' q) (q : List (Fin d)) (away : q≠p.val) :
    operations M h n q=operations M h n' q := by
  by_cases hit : q∈nodes g.tree
  · have no : (⟨q,hit⟩ : Node g)≠p := fun eq => away (congrArg Subtype.val eq)
    simp [operations,lookup,hit,common _ no]
  · simp [operations,lookup,hit]

#print axioms pair
#print axioms accepted
end WellNestedWordProblem.Exchange.FieldModel
