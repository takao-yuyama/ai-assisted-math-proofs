import WellNestedWordProblem.RelativeSurfaceMaps.ContractionAction
import WNBassCyclicAttachments

namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

variable {V G : Type} [Group G] (t : Rooted V) (contract : Set (Upper t))

noncomputable def surviving (e : Upper t) (h : e ∉ contract) : Upper (tree t contract) :=
  ⟨project t contract e.val, fun eq =>
    e.property ((retained_upper t contract e h).symm.trans (congrArg Subtype.val eq))⟩

theorem surviving_parent (e : Upper t) (h : e ∉ contract) :
    (tree t contract).parent (surviving t contract e h).val =
      project t contract (t.parent e.val) :=
  congrArg (project t contract ∘ t.parent) (retained_upper t contract e h)

theorem surviving_injective {e f : Upper t} (he : e ∉ contract) (hf : f ∉ contract)
    (eq : surviving t contract e he = surviving t contract f hf) : e = f := by
  apply Subtype.ext
  exact (retained_upper t contract e he).symm.trans
    ((congrArg (fun u : Upper (tree t contract) => u.val.val) eq).trans (retained_upper t contract f hf))

theorem surviving_ends {e : Upper t} (h : e ∉ contract) {x y : V} (p : Ends t e x y) :
    Ends (tree t contract) (surviving t contract e h) (project t contract x) (project t contract y) := by
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,surviving_parent t contract e h⟩
  · exact Or.inr ⟨rfl,surviving_parent t contract e h⟩

variable (a : Action G V t) (inv : Invariant t contract a)

include inv in
theorem surviving_move (g : G) (e : Upper t) (h : e ∉ contract) :
    moveEdge (action t contract a inv) g (surviving t contract e h) =
      surviving t contract (moveEdge a g e) (h ∘ (preserved t contract a inv g e).mp) := by
  let p : Ends t e e.val (t.parent e.val) := Or.inl ⟨rfl,rfl⟩
  have old := move_ends a g p
  have new := move_ends (action t contract a inv) g (surviving_ends t contract h p)
  rw [project_equivariant, project_equivariant] at new
  exact ends_unique _ new (surviving_ends t contract _ old)

include inv in
theorem retained_fixed (e : Upper t) (h : e ∉ contract) :
    Fix (action t contract a inv) (project t contract e.val) ⊓
      Fix (action t contract a inv) (project t contract (t.parent e.val)) =
      Fix a e.val ⊓ Fix a (t.parent e.val) := by
  ext k
  constructor
  · rintro ⟨left, right⟩
    let f := surviving t contract e h
    let p : Ends (tree t contract) f (project t contract e.val) (project t contract (t.parent e.val)) :=
      Or.inl ⟨rfl, surviving_parent t contract e h⟩
    have e' := move_ends (action t contract a inv) k p
    rw [show (action t contract a inv).act k (project t contract e.val) = _ from left,
      show (action t contract a inv).act k (project t contract (t.parent e.val)) = _ from right] at e'
    have eq := ends_unique _ e' p
    have same : moveEdge a k e = e := surviving_injective t contract _ h
      ((surviving_move t contract a inv k e h).symm.trans eq)
    have old := move_ends a k (Or.inl ⟨rfl,rfl⟩ : Ends t e e.val (t.parent e.val))
    rw [same] at old
    rcases old with ⟨x,y⟩ | ⟨x,y⟩
    · exact ⟨x.symm,y.symm⟩
    · have swap : project t contract e.val = project t contract (t.parent e.val) :=
        left.symm.trans ((project_equivariant t contract a inv k e.val).trans (congrArg (project t contract) y.symm))
      exact (WellNestedWordProblem.Geometry.TreeSplitting.graph (tree t contract) |>.loopless.irrefl _
        (swap ▸ remains t contract e h)).elim
  · rintro ⟨left,right⟩
    exact ⟨(project_equivariant t contract a inv k e.val).trans (congrArg (project t contract) left),
      (project_equivariant t contract a inv k (t.parent e.val)).trans (congrArg (project t contract) right)⟩

include inv in
/-- Every edge of the quotient has the stabilizer of its unique old
uncollapsed edge. This is the pointwise stabilizer of the geometric edge. -/
theorem edge_stabilizers {x y : Vertex t contract} (ed : (tree t contract).Adj x y) :
    ∃ (e : Upper t), e ∉ contract ∧
      Fix (action t contract a inv) x ⊓ Fix (action t contract a inv) y =
        Fix a e.val ⊓ Fix a (t.parent e.val) := by
  obtain ⟨e,h,⟨l,r⟩ | ⟨l,r⟩⟩ := lifts t contract ed
  · exact ⟨e,h,l ▸ r ▸ retained_fixed t contract a inv e h⟩
  · exact ⟨e,h,(inf_comm ..).trans (l ▸ r ▸ retained_fixed t contract a inv e h)⟩

include inv in
theorem no_inversion (no : NoInversion a) : NoInversion (action t contract a inv) := by
  intro g x y ed first second
  let A := action t contract a inv
  let p := project t contract
  have cannot (e : Upper t) (keep : e ∉ contract)
      (left : A.act g (p e.val) = p (t.parent e.val))
      (right : A.act g (p (t.parent e.val)) = p e.val) : False := by
    have path := surviving_ends t contract keep (Or.inl ⟨rfl,rfl⟩ :
      Ends t e e.val (t.parent e.val))
    have opposite := move_ends A g path
    rw [left,right] at opposite
    have fixed := ends_unique _ opposite path.swap
    have eq := surviving_injective t contract _ keep
      ((surviving_move t contract a inv g e keep).symm.trans fixed)
    have source := moveEdge_spec a g e
    rw [eq] at source
    rcases source with ⟨same,_⟩ | ⟨start,finish⟩
    · have impossible : p e.val = p (t.parent e.val) :=
        (congrArg p same).trans ((project_equivariant t contract a inv g e.val).symm.trans left)
      have retained := remains t contract e keep
      change project t contract e.val = project t contract (t.parent e.val) at impossible
      rw [impossible] at retained
      exact (WellNestedWordProblem.Geometry.TreeSplitting.graph (tree t contract) |>.loopless.irrefl _ retained)
    · exact no g e.val (t.parent e.val) (Or.inl ⟨e.property,rfl⟩) finish.symm start.symm
  obtain ⟨e, keep, ⟨l,r⟩ | ⟨l,r⟩⟩ := lifts t contract ed
  · exact cannot e keep (by simpa only [p,l,r] using first) (by simpa only [p,l,r] using second)
  · exact cannot e keep (by simpa only [p,l,r] using second) (by simpa only [p,l,r] using first)

#print axioms no_inversion
#print axioms surviving_move
#print axioms edge_stabilizers
end WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
