import WNBassCylinderCoordinates
import WNGeometryRootedPaths

/-! Contracting a spanning forest in a tree. For the rooted representation
the vertex of a contracted component is its topmost original vertex.
Compare Tau Ceti's Serre-graph collapse and Guirardel–Levitt, §1.4.1. -/
namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {V : Type} (t : Rooted V) (contract : Set (Upper t))

noncomputable def label (e : Upper t) : Bool := open Classical in decide (e ∈ contract)
noncomputable abbrev top := WellNestedWordProblem.BassSerre.Cylinders.top t (label t contract) true
def Kept (v : V) : Prop := ∀ h : v ≠ t.root, (⟨v,h⟩ : Upper t) ∉ contract

theorem root_kept : Kept t contract t.root := fun h => (h rfl).elim

theorem top_root : top t contract t.root = t.root := by
  change WellNestedWordProblem.BassSerre.Cylinders.top t (label t contract) true t.root = t.root
  rw [WellNestedWordProblem.BassSerre.Cylinders.top, dite_eq_left rfl]

theorem top_kept_of_kept {v : V} (h : Kept t contract v) : top t contract v = v := by
  classical
  change WellNestedWordProblem.BassSerre.Cylinders.top t (label t contract) true v = v
  rw [WellNestedWordProblem.BassSerre.Cylinders.top]
  split
  · rfl
  · rename_i ne
    have f : label t contract ⟨v,ne⟩ ≠ true := by simpa [label] using h ne
    rw [ite_eq_right f]

theorem top_step (e : Upper t) (h : e ∈ contract) :
    top t contract e.val = top t contract (t.parent e.val) := by
  have mark : label t contract e = true := by
    classical
    simp [label, h]
  simpa only [mark] using WellNestedWordProblem.BassSerre.Cylinders.top_step t (label t contract) e

theorem top_kept (v : V) : Kept t contract (top t contract v) := by
  classical
  by_cases root : v = t.root
  · rw [root, top_root]
    exact root_kept t contract
  let e : Upper t := ⟨v,root⟩
  by_cases small : e ∈ contract
  · rw [top_step t contract e small]
    exact top_kept (t.parent v)
  · have h : Kept t contract v := fun _ => small
    rw [top_kept_of_kept t contract h]
    exact h
termination_by t.height v
decreasing_by have := t.lower v root; omega

abbrev Vertex := {v : V // Kept t contract v}
noncomputable def project (v : V) : Vertex t contract := ⟨top t contract v, top_kept t contract v⟩

theorem project_retained (v : Vertex t contract) : project t contract v.val = v :=
  Subtype.ext (top_kept_of_kept t contract v.property)

noncomputable def level (v : V) : ℕ := open Classical in
  if h : v = t.root then 0
  else level (t.parent v) + if (⟨v,h⟩ : Upper t) ∈ contract then 0 else 1
termination_by t.height v
decreasing_by have := t.lower v h; omega

theorem level_top (v : V) : level t contract (top t contract v) = level t contract v := by
  classical
  by_cases root : v = t.root
  · rw [root, top_root]
  let e : Upper t := ⟨v,root⟩
  by_cases small : e ∈ contract
  · calc
      level t contract (top t contract v) = level t contract (top t contract (t.parent v)) :=
        congrArg (level t contract) (top_step t contract e small)
      _ = level t contract (t.parent v) := level_top (t.parent v)
      _ = level t contract v := by
        conv => rhs; rw [level, dite_eq_right root, ite_eq_left small, add_zero]
  · rw [top_kept_of_kept t contract (fun _ => small)]
termination_by t.height v
decreasing_by have := t.lower v root; omega

/-- The actual quotient tree has a parent given by moving through
one retained edge and then to the top of the next component. -/
noncomputable def tree : Rooted (Vertex t contract) where
  root := ⟨t.root, root_kept t contract⟩
  parent v := project t contract (t.parent v.val)
  height v := level t contract v.val
  root_zero := by
    change level t contract t.root = 0
    rw [level, dite_eq_left rfl]
  zero_root v zero := by
    apply Subtype.ext
    by_contra ne
    have h := v.property ne
    change level t contract v.val = 0 at zero
    rw [level, dite_eq_right ne, ite_eq_right h] at zero
    omega
  lower v vr := by
    have ne : v.val ≠ t.root := fun eq => vr (Subtype.ext eq)
    change level t contract (top t contract (t.parent v.val)) + 1 = level t contract v.val
    rw [level_top]
    conv => rhs; rw [level, dite_eq_right ne, ite_eq_right (v.property ne)]

theorem collapses (e : Upper t) (h : e ∈ contract) :
    project t contract e.val = project t contract (t.parent e.val) :=
  Subtype.ext (top_step t contract e h)

theorem retained_upper (e : Upper t) (h : e ∉ contract) :
    (project t contract e.val).val = e.val := top_kept_of_kept t contract (fun _ => h)

theorem remains (e : Upper t) (h : e ∉ contract) :
    (tree t contract).Adj (project t contract e.val) (project t contract (t.parent e.val)) := by
  exact Or.inl ⟨fun eq => e.property ((retained_upper t contract e h).symm.trans (congrArg Subtype.val eq)),
    congrArg (project t contract ∘ t.parent) (retained_upper t contract e h)⟩

theorem lifts {x y : Vertex t contract} (h : (tree t contract).Adj x y) :
    ∃ e : Upper t, e ∉ contract ∧
      ((project t contract e.val = x ∧ project t contract (t.parent e.val) = y) ∨
       (project t contract e.val = y ∧ project t contract (t.parent e.val) = x)) := by
  rcases h with ⟨ne,rfl⟩ | ⟨ne,rfl⟩
  · have nr : x.val ≠ t.root := fun eq => ne (Subtype.ext eq)
    exact ⟨⟨x.val,nr⟩,x.property nr,Or.inl ⟨project_retained t contract x,rfl⟩⟩
  · have nr : y.val ≠ t.root := fun eq => ne (Subtype.ext eq)
    exact ⟨⟨y.val,nr⟩,y.property nr,Or.inr ⟨project_retained t contract y,rfl⟩⟩

#print axioms tree
#print axioms lifts
end WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
