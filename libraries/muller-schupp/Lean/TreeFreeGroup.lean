import TreeBasisLabels
import TreeCover
import VirtuallyFreeWords

/-! A group acting freely on a tree is free. The edge-orbit basis has the
universal mapping property: arbitrary edge values integrate along the tree,
are constant on the chosen representative domain, and yield a homomorphism.
An explicit permutation model of free words detects all reduced relations. -/
namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.FreeWordProblem MullerSchupp.GrammarDifferences
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {G V Z : Type} [GroupLaw G] [GroupLaw Z] {t : Rooted V} {a : Action G V t}

noncomputable def potential (f : Edge t → Z) (v : V) : Z := by
  classical
  exact if h : v=t.root then 𝟙 else
    potential f (t.parent v) ⋆ f ⟨t.parent v,v,Or.inr ⟨h,rfl⟩⟩
termination_by t.height v
decreasing_by have := t.lower v h; omega

@[simp] theorem potential_root (f : Edge t → Z) : potential f t.root=𝟙 := by
  rw [potential]; simp

theorem potential_edge (f : Edge t → Z) (symm : ∀ e, f e.rev=ι (f e)) (e : Edge t) :
    potential f e.dst=potential f e.src ⋆ f e := by
  obtain ⟨v,w,edge⟩ := e
  rcases edge with ⟨rv,rfl⟩ | ⟨rw,rfl⟩
  · let u : Edge t := ⟨t.parent v,v,Or.inr ⟨rv,rfl⟩⟩
    have val : potential f v=potential f (t.parent v) ⋆ f u := by
      rw [potential]; simp [rv,u]
    change potential f (t.parent v) = potential f v ⋆ f u.rev
    rw [val,symm,GroupLaw.assoc,GroupLaw.mul_inv,GroupLaw.mul_one]
  · change potential f w=_
    rw [potential]; simp [rw]

variable (d : Domain a) (free : VertexFree a) (no : NoInversion a)

include no in
private theorem pot_move (assign : TreeBasis d → Z) (g : G) (v : V) :
    let f := edgeLabel d assign
    potential f (a.act g v)=potential f (a.act g t.root) ⋆ potential f v := by
  classical
  let f := edgeLabel d assign
  by_cases h : v=t.root
  · subst v; simp
  · let e : Edge t := ⟨t.parent v,v,Or.inr ⟨h,rfl⟩⟩
    have moved := potential_edge f (label_rev d no assign) (a.onEdge g e)
    have parent := pot_move assign g (t.parent v)
    change potential f (a.act g v)=potential f (a.act g (t.parent v)) ⋆ f (a.onEdge g e) at moved
    have lab : f (a.onEdge g e)=f e := label_move d assign g e
    rw [parent,lab] at moved
    change potential f (a.act g v)=potential f (a.act g t.root) ⋆ potential f e.dst
    rw [potential_edge f (label_rev d no assign) e]
    exact moved.trans (GroupLaw.assoc ..)
termination_by t.height v
decreasing_by have := t.lower v h; omega

include free no in
private theorem pot_point (assign : TreeBasis d → Z) (q : Orbit a) :
    potential (edgeLabel d assign) (d.point q)=𝟙 := by
  classical
  by_cases home : q=orbitOf a t.root
  · subst q; simp [d.start]
  · obtain ⟨p,less,adj⟩ := d.link q home
    let e : Edge t := ⟨d.point p,d.point q,adj⟩
    have trivial : change d e=𝟙 := by simp [change,e,coordinate_point d free,show ι (𝟙 : G)=𝟙 from (PathGrowth.inv_unique (GroupLaw.one_mul 𝟙)).symm]
    have flat := label_flat d free assign e trivial
    have prev := pot_point assign p
    have edge := potential_edge (edgeLabel d assign) (label_rev d no assign) e
    change potential _ (d.point q)=potential _ (d.point p) ⋆ _ at edge
    rw [prev,flat,GroupLaw.mul_one] at edge
    exact edge
termination_by d.level q

private noncomputable def develop (assign : TreeBasis d → Z) (g : G) :=
  potential (edgeLabel d assign) (a.act g t.root)

theorem develop_one (assign : TreeBasis d → Z) : develop d assign 𝟙=𝟙 := by simp [develop,a.unit]
include no in
theorem develop_mul (assign : TreeBasis d → Z) (g h : G) :
    develop d assign (g⋆h)=develop d assign g ⋆ develop d assign h := by
  simp only [develop,a.mul]
  exact pot_move d no assign g (a.act h t.root)

include free no in
theorem develop_coord (assign : TreeBasis d → Z) (v : V) :
    develop d assign (coordinate d v)=potential (edgeLabel d assign) v := by
  have e := pot_move d no assign (coordinate d v) (d.point (orbitOf a v))
  dsimp only at e
  rw [located,pot_point d free no assign,GroupLaw.mul_one] at e
  exact e.symm

include free no in
theorem develop_basis (assign : TreeBasis d → Z) (b : TreeBasis d) :
    develop d assign (treeGen d b)=assign b := by
  have inv (g : G) : develop d assign (ι g)=ι (develop d assign g) := by
    apply MullerSchupp.PathGrowth.inv_unique
    rw [← develop_mul d no assign,GroupLaw.mul_inv,develop_one]
  change develop d assign (ι (coordinate d b.val.src) ⋆ coordinate d b.val.dst)=_
  rw [develop_mul d no,inv,develop_coord d free no,develop_coord d free no,
    potential_edge (edgeLabel d assign) (label_rev d no assign) b.val,MullerSchupp.PathGrowth.inv_left,label_basis]

include free no in
theorem tree_free_basis : FreeOn (treeGen d) := by
  apply MullerSchupp.FreeBasisTest.free_of_universal
  intro Z law assign
  exact ⟨develop d assign,develop_one d assign,develop_mul d no assign,develop_basis d free no assign⟩

include free no in
private theorem coord_spelt (v : V) : ∃ w, read (letter (treeGen d)) w=coordinate d v := by
  classical
  by_cases home : v=t.root
  · subst v
    refine ⟨[],?_⟩
    have e := coordinate_point d free (orbitOf a t.root)
    rw [d.start] at e
    exact e.symm
  · let e : Edge t := ⟨t.parent v,v,Or.inr ⟨home,rfl⟩⟩
    obtain ⟨w,hw⟩ := coord_spelt (t.parent v)
    obtain ⟨z,hz⟩ := step_spelt d free no e
    refine ⟨w++z,?_⟩
    rw [read_append,hw,hz]
    exact MullerSchupp.PathGrowth.inv_left' (coordinate d (t.parent v)) (coordinate d v)
termination_by t.height v
decreasing_by have := t.lower v home; omega

theorem free_action_basis (free : VertexFree a) (no : NoInversion a) :
    ∃ (B : Type) (gen : B → G), FreeOn gen ∧ ∀ g, ∃ w, read (letter gen) w=g := by
  let d := connectedDomain a
  refine ⟨TreeBasis d,treeGen d,tree_free_basis d free no,?_⟩
  intro g
  obtain ⟨w,hw⟩ := coord_spelt d free no (a.act g t.root)
  have base := coordinate_point d free (orbitOf a t.root)
  rw [d.start] at base
  exact ⟨w,by simpa only [coordinate_act d free,base,GroupLaw.mul_one] using hw⟩

theorem isVirtuallyFree_of_tree (no : NoInversion a) (orbits : FiniteOrbits a) (finite : FiniteStabilizers a) :
    MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G := by
  obtain ⟨H,free,rs,cover⟩ := vertex_free_finite_index no orbits finite
  let K := {g : G // H.mem g}
  let sub : Action K V t := ⟨fun k => a.act k.val,a.unit,fun g h => a.mul g.val h.val,fun k {_ _} e => a.edge k.val e⟩
  have sf : VertexFree sub := fun k v h => Subtype.ext (free _ k.property v h)
  have sn : NoInversion sub := fun k v w => no k.val v w
  obtain ⟨B,base,rel,spells⟩ := free_action_basis sf sn
  let gen (b : B) := (base b).val
  have commute (w : List (Signed B)) : (read (letter base) w).val=read (letter gen) w := by
    induction w with
    | nil => rfl
    | cons head w ih =>
      obtain ⟨b,s⟩ := head
      cases s <;> change _ ⋆ (read (letter base) w).val = _ ⋆ read (letter gen) w <;> rw [ih] <;> rfl
  refine ⟨B,gen,fun w red unit => rel w red (Subtype.ext ((commute w).trans unit)),rs,?_⟩
  intro g
  obtain ⟨r,hr,k,hk,eq⟩ := cover g
  obtain ⟨w,hw⟩ := spells ⟨k,hk⟩
  exact ⟨r,hr,w,by rw [← commute,hw]; exact eq⟩

end MullerSchupp.GroupTree
