import WNExchangeFieldModel
import WNExchangeIndependentField

/-! Four points of the actual heavy event give the signed comparison while
one selected column and one selected auxiliary pair vary independently. -/
namespace WellNestedWordProblem.Exchange.FieldRectangle
open WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.NodeFields WellNestedWordProblem.Exchange.GrammarCorners WellNestedWordProblem.Exchange.Minority
open WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.Address WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.CornerNode
variable {d B : Nat} {sg : Fin d→Bool} {g : Grid d sg} {G T H X Y : Type} [Group G]
variable {M : Model g G T H X Y} {e : T→G} {mark : T} [Fintype (Index M e)] {wt : Index M e→ℝ}

def Event (R : Record g e mark (sp M e) (cs M e) (ex M e) wt B)
    (h : H) (a : Col g→X) (b : Node g→Y) := ∃hit : Good M e (h,a,b), ⟨(h,a,b),hit⟩∈R.event

def put {J V : Type} [DecidableEq J] (i : J) (outside : {j // j≠i}→V) (v : V) := (Equiv.funSplitAt i V).symm (v,outside)

@[simp] theorem put_same {J V : Type} [DecidableEq J] (i : J) (outside : {j // j≠i}→V) (v : V) :
    put i outside v i=v := by simp [put,Equiv.funSplitAt,Equiv.piSplitAt]

theorem put_else {J V : Type} [DecidableEq J] (i : J) (outside : {j // j≠i}→V) (v v' : V) (j : J) (ne : j≠i) :
    put i outside v j=put i outside v' j := by simp [put,Equiv.funSplitAt,Equiv.piSplitAt,ne]

theorem compare_fields (R : Record g e mark (sp M e) (cs M e) (ex M e) wt B) {w : Nat} (spell : Spelling M e w)
    (one : e mark=1) (address : Node g) (atP : At address.1 (.node R.kids) g.tree) (h : H)
    (c c' : Col g→X) (n n' : Node g→Y) (columns : ∀j,j≠R.column → c j=c' j)
    (nodes : ∀j,j≠address → n j=n' j)
    (ok : Event R h c n) (ok' : Event R h c' n) (other : Event R h c n') (other' : Event R h c' n') :
    let u := M.aux address (n address)
    let v := M.aux address (n' address)
    let a := product (row M c)
    let b := product (row M c')
    F a u.1 u.2 b (jobs (M.coeff h) sg R.minor) = F a v.1 v.2 b (jobs (M.coeff h) sg R.minor) := by
  obtain ⟨hc,ec⟩ := ok
  obtain ⟨hc',ec'⟩ := ok'
  obtain ⟨hn,en⟩ := other
  obtain ⟨hn',en'⟩ := other'
  let o := operations M h n
  let O := operations M h n'
  have out := ops_outside M h address n n' nodes
  have raw (f f' : Col g→X) (h₀ : Good M e (h,f,n)) (h₁ : Good M e (h,f',n)) (h₂ : Good M e (h,f,n')) (h₃ : Good M e (h,f',n'))
      (e₀ : ⟨(h,f,n),h₀⟩∈R.event) (e₁ : ⟨(h,f',n),h₁⟩∈R.event)
      (e₂ : ⟨(h,f,n'),h₂⟩∈R.event) (e₃ : ⟨(h,f',n'),h₃⟩∈R.event)
      (off : ∀j,j≠R.column → f j=f' j) := WellNestedWordProblem.Exchange.GrammarCorners.four R one atP
        ⟨_,h₀⟩ ⟨_,h₁⟩ ⟨_,h₂⟩ ⟨_,h₃⟩ (row M f) (row M f') o O (M.coeff h)
        (pair M e spell R h n f f' h₀ h₁ e₀ e₁ off) (pair M e spell R h n' f f' h₂ h₃ e₂ e₃ off)
        rfl rfl rfl rfl out
  cases side : R.side
  · simpa [side,o,O,operations,lookup,address.property] using
      raw c' c hc' hc hn' hn ec' ec en' en (fun j hj => (columns j hj).symm)
  · simpa [side,o,O,operations,lookup,address.property] using raw c c' hc hc' hn hn' ec ec' en en' columns

theorem rectangular (R : Record g e mark (sp M e) (cs M e) (ex M e) wt B) {w : Nat} (spell : Spelling M e w)
    (one : e mark=1) (address : Node g) (atP : At address.1 (.node R.kids) g.tree) (h : H)
    (cr : {j : Col g // j≠R.column}→X) (nr : {j : Node g // j≠address}→Y) (x x' : X) (y y' : Y) :
    let E := fun A Z => Event R h (put R.column cr A) (put address nr Z)
    E x y → E x' y → E x y' → E x' y' →
    let a := product (row M (put R.column cr x))
    let b := product (row M (put R.column cr x'))
    F a (M.aux address y).1 (M.aux address y).2 b (jobs (M.coeff h) sg R.minor) =
      F a (M.aux address y').1 (M.aux address y').2 b (jobs (M.coeff h) sg R.minor) := by
  intro E h₀ h₁ h₂ h₃
  simpa only [put_same] using compare_fields R spell one address atP h _ _ _ _
    (put_else R.column cr x x') (put_else address nr y y') h₀ h₁ h₂ h₃

#print axioms rectangular
end WellNestedWordProblem.Exchange.FieldRectangle
