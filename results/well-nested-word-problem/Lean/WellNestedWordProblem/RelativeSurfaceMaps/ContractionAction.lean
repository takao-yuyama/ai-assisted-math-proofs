import WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
import WNBassCoordinates

namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] (t : Rooted V) (contract : Set (Upper t))

def Contracted (x y : V) : Prop := ∃ e : Upper t, Ends t e x y ∧ e ∈ contract

theorem connected_to_top (v : V) :
    Relation.EqvGen (Contracted t contract) v (top t contract v) := by
  classical
  by_cases root : v = t.root
  · subst v
    rw [top_root]
    exact .refl _
  let e : Upper t := ⟨v, root⟩
  by_cases h : e ∈ contract
  · rw [top_step t contract e h]
    exact .trans _ _ _ (.rel _ _ ⟨e, Or.inl ⟨rfl,rfl⟩,h⟩)
      (connected_to_top (t.parent v))
  · rw [top_kept_of_kept t contract (fun _ => h)]
    exact .refl _
termination_by t.height v
decreasing_by have := t.lower v root; omega

theorem project_eq_iff {x y : V} :
    project t contract x = project t contract y ↔ Relation.EqvGen (Contracted t contract) x y := by
  constructor
  · intro same
    have eq := congrArg Subtype.val same
    change top t contract x = top t contract y at eq
    exact .trans _ _ _ (connected_to_top t contract x) (.symm _ _ (eq ▸ connected_to_top t contract y))
  · intro reach
    induction reach with
    | rel x y edge =>
      obtain ⟨e, ends, hc⟩ := edge
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact collapses t contract e hc
      · exact (collapses t contract e hc).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (a : Action G V t)
def Invariant : Prop := ∀ (g : G) (e : Upper t), e ∈ contract → moveEdge a g e ∈ contract

variable (inv : Invariant t contract a)
include inv in
theorem preserved (g : G) (e : Upper t) : moveEdge a g e ∈ contract ↔ e ∈ contract := by
  refine ⟨fun h => ?_, inv g e⟩
  have back := inv g⁻¹ _ h
  rwa [←moveEdge_mul, show MullerSchupp.GroupComparisons.GroupLaw.mul g⁻¹ g = 1 from inv_mul_cancel g,
    show moveEdge a 1 e = e from moveEdge_one a e] at back

include inv in
theorem project_move_eq (g : G) {x y : V} (h : project t contract x = project t contract y) :
    project t contract (a.act g x) = project t contract (a.act g y) := by
  have reach := (project_eq_iff t contract).mp h
  clear h
  apply (project_eq_iff t contract).mpr
  induction reach with
  | rel x y edge =>
    obtain ⟨e,ends,hc⟩ := edge
    exact .rel _ _ ⟨_, move_ends a g ends, inv g e hc⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

include inv in
theorem adjacency_move (g : G) {x y : V} {e : Upper t} (endpoints : Ends t e x y) (hc : e ∉ contract) :
    (tree t contract).Adj (project t contract (a.act g x)) (project t contract (a.act g y)) := by
  have adj := remains t contract (moveEdge a g e) (hc ∘ (preserved t contract a inv g e).mp)
  rcases move_ends a g endpoints with ⟨p,q⟩ | ⟨p,q⟩
  · rwa [q,p] at adj
  · rw [q,p] at adj
    exact adj.symm

noncomputable def action : Action G (Vertex t contract) (tree t contract) where
  act g x := project t contract (a.act g x.val)
  unit x := by
    rw [a.unit]
    exact project_retained t contract x
  mul g h x := by
    rw [a.mul]
    exact project_move_eq t contract a inv g ((project_retained t contract _).symm)
  edge g x y e := by
    obtain ⟨edge, retained, ⟨left,right⟩ | ⟨left,right⟩⟩ := lifts t contract e
    · have first := project_move_eq t contract a inv g (left.trans (project_retained t contract x).symm)
      have second := project_move_eq t contract a inv g (right.trans (project_retained t contract y).symm)
      have step := adjacency_move t contract a inv g (e := edge) (Or.inl ⟨rfl,rfl⟩) retained
      exact first ▸ second ▸ step
    · have first := project_move_eq t contract a inv g (left.trans (project_retained t contract y).symm)
      have second := project_move_eq t contract a inv g (right.trans (project_retained t contract x).symm)
      have step := adjacency_move t contract a inv g (e := edge) (Or.inr ⟨rfl,rfl⟩) retained
      exact first ▸ second ▸ step

@[simp] theorem project_equivariant (g : G) (v : V) :
    (action t contract a inv).act g (project t contract v) = project t contract (a.act g v) :=
  project_move_eq t contract a inv g (project_retained t contract _)

#print axioms project_eq_iff
#print axioms action
end WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
