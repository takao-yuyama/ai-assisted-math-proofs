import WNBranchBlueLocal
import WNBranchSibling

/-! A one-sibling replacement fixes the complete, indexed tuple of
blue group values. The interval meeting the circular seam is included. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
open WellNestedMCFG WellNestedWordProblem.SiblingGap
variable {T N G : Type} [Group G]

def visible (ev : T→G) (args : List (Tuple T)) (a : ℕ) : Symbol T→G⊕ℕ
  | .inl t => .inl (ev t)
  | .inr (i,j) => if i=a then .inr j else .inl (atomValue ev args (.inr (i,j)))

private theorem non_hole (ev : T→G) (u : List (Tuple T)) (a : ℕ) {l : List (Symbol T)}
    (no : some a∉l.map child) : l.map (visible ev u a)=(l.map (atomValue ev u)).map Sum.inl := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  cases x with
  | inl t => simp [visible,atomValue,evalSymbol]
  | inr x =>
    obtain ⟨i,j⟩ := x
    have ne : i≠a := fun e => no (List.mem_map.mpr ⟨_,hx,congrArg some e⟩)
    simp [visible,ne]

private theorem other_child (ev : T→G) (u v : List (Tuple T)) (a b : ℕ)
    (off : ∀i,i≠b → u.getD i []=v.getD i []) {l : List (Symbol T)} (no : some b∉l.map child) :
    l.map (visible ev u a)=l.map (visible ev v a) := by
  apply List.map_congr_left
  intro x hx
  cases x with
  | inl t => rfl
  | inr x =>
    obtain ⟨i,j⟩ := x
    have ne : i≠b := fun e => no (List.mem_map.mpr ⟨_,hx,congrArg some e⟩)
    simp only [visible,atomValue,evalSymbol,off i ne]

theorem sibling_values {Γ : Grammar T N} (wn : Γ.WellNested) {p : Rule T N} (rule : p∈Γ.rules)
    {O} (ctx : Branch Γ p.head O) (ev : T→G) (unit : ∀w∈Γ.language,(w.map ev).prod=1)
    {a b : ℕ} (ne : a≠b) (u v : List (Tuple T)) (hu : List.Forall₂ Γ.Derives p.body u)
    (hv : List.Forall₂ Γ.Derives p.body v) (off : ∀i,i≠b → u.getD i []=v.getD i []) :
    circleValue ((scope O p).map (visible ev u a))=circleValue ((scope O p).map (visible ev v a)) := by
  obtain ⟨l,mid,r,split,inside|outside⟩ := in_branch wn rule ctx ev unit ne u v hu hv off
  · obtain ⟨noL,noR,noM,eq⟩ := inside
    simp only [split,List.map_append,List.append_assoc]
    rw [other_child ev u v a b off noL,other_child ev u v a b off noR,
      non_hole ev u a noM,non_hole ev v a noM]
    exact equal_middle _ _ _ _ eq
  · obtain ⟨noM,noL,noR,eq⟩ := outside
    simp only [split,List.map_append,List.append_assoc]
    rw [other_child ev u v a b off noM,non_hole ev u a noL,non_hole ev u a noR,
      non_hole ev v a noL,non_hole ev v a noR]
    exact equal_ends _ _ _ _ _ (by simpa only [List.map_append,List.prod_append] using eq)

#print axioms sibling_values
end WellNestedWordProblem.OrderedBranch.Circular
