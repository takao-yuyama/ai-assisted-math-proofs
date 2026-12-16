import WellNestedWordProblem.RelativeSurfaceMaps.StrictRefinements
namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {V:Type} (t:Rooted V) (W:V→Type) (localTree:∀v,Rooted (W v))
/- At the child end of a base edge the local tree is rooted at
its chosen attaching point. The other attaching point is in the parent fibre. -/
variable (port:(u:Upper t)→W (t.parent u.val))
abbrev Node:=Sigma W
def root:Node W:=⟨t.root,(localTree t.root).root⟩
def upperEnd (e:Upper t):Node W:=⟨e.val,(localTree e.val).root⟩
def lowerEnd (e:Upper t):Node W:=⟨t.parent e.val,port e⟩

noncomputable def baseHeight (v:V):ℕ:=open Classical in
  if h:v=t.root then 0 else baseHeight (t.parent v)+(localTree (t.parent v)).height (port ⟨v,h⟩)+1
termination_by t.height v
decreasing_by have:=t.lower v h;omega

noncomputable def previous (a:Node W):Node W:=open Classical in
  if a.2≠(localTree a.1).root then ⟨a.1,(localTree a.1).parent a.2⟩
  else if h:a.1≠t.root then lowerEnd t W port ⟨a.1,h⟩ else root t W localTree

noncomputable def tree:Rooted (Node W) where
  root:=root t W localTree
  parent:=previous t W localTree port
  height a:=baseHeight t W localTree port a.1+(localTree a.1).height a.2
  root_zero:=by
    change baseHeight t W localTree port t.root+(localTree t.root).height (localTree t.root).root=0
    rw [baseHeight,dite_eq_left rfl,(localTree t.root).root_zero]
  zero_root:=by
    rintro ⟨v,x⟩ eq
    change baseHeight t W localTree port v+(localTree v).height x=0 at eq
    have zero:(localTree v).height x=0:=by omega
    obtain rfl: x=(localTree v).root:=(localTree v).zero_root _ zero
    by_cases h:v=t.root
    · subst v;rfl
    · rw [baseHeight,dite_eq_right h] at eq;omega
  lower:=by
    classical
    rintro ⟨v,x⟩ away
    change baseHeight t W localTree port (previous t W localTree port ⟨v,x⟩).1+
      (localTree (previous t W localTree port ⟨v,x⟩).1).height (previous t W localTree port ⟨v,x⟩).2+1=
        baseHeight t W localTree port v+(localTree v).height x
    by_cases h:x=(localTree v).root
    · subst x
      have ne:v≠t.root:=by rintro rfl;exact away rfl
      have pr:previous t W localTree port ⟨v,(localTree v).root⟩=lowerEnd t W port ⟨v,ne⟩:=by simp [previous,ne]
      rw [pr,(localTree v).root_zero,add_zero,baseHeight.eq_1 (v:=v),dite_eq_right ne]
      rfl
    · have pr:previous t W localTree port ⟨v,x⟩=⟨v,(localTree v).parent x⟩:=by simp [previous,h]
      rw [pr,add_assoc,(localTree v).lower x h]

/-- A geometric edge in the tree of trees is either an edge inside one
fibre or the single bridge specified for an edge of the base tree. -/
inductive Join:Node W→Node W→Prop
| within (v) {x y:W v} (adj:(localTree v).Adj x y):Join ⟨v,x⟩ ⟨v,y⟩
| down (e:Upper t):Join (upperEnd t W localTree e) (lowerEnd t W port e)
| up (e:Upper t):Join (lowerEnd t W port e) (upperEnd t W localTree e)

theorem Join.symm {x y:Node W} (h:Join t W localTree port x y):Join t W localTree port y x:=by
  cases h with
  | within v e=>exact .within v e.symm
  | down e=>exact .up e
  | up e=>exact .down e

theorem joins {x y:Node W}:(tree t W localTree port).Adj x y ↔ Join t W localTree port x y:=by
  classical
  have away {v:V} {x:W v} (ne:x≠(localTree v).root):(⟨v,x⟩:Node W)≠root t W localTree:=by
    rintro eq
    obtain rfl:v=t.root:=congrArg Sigma.fst eq
    exact ne (eq_of_heq (Sigma.mk.inj eq).2)
  have below (e:Upper t):(upperEnd t W localTree e)≠root t W localTree:=fun eq=>e.property (congrArg Sigma.fst eq)
  have back (a:Node W) (h:a≠root t W localTree):
      Join t W localTree port a (previous t W localTree port a):=by
    rcases a with ⟨v,x⟩
    by_cases inner:x=(localTree v).root
    · subst x
      have ne:v≠t.root:=by rintro rfl;exact h rfl
      simpa [previous,upperEnd,ne] using Join.down (localTree:=localTree) (port:=port) (⟨v,ne⟩:Upper t)
    · simpa [previous,inner] using Join.within (t:=t) (port:=port) v (Or.inl ⟨inner,rfl⟩:(localTree v).Adj x ((localTree v).parent x))
  constructor
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact back _ h
    · exact (back _ h).symm
  · intro h
    have down (e:Upper t):(tree t W localTree port).Adj (upperEnd t W localTree e) (lowerEnd t W port e):=by
      exact Or.inl ⟨below e,by simp [tree,upperEnd,previous,e.property]⟩
    cases h with
    | down e=>exact down e
    | up e=>exact (down e).symm
    | within v adj=>
      rcases adj with ⟨ne,rfl⟩|⟨ne,rfl⟩
      · exact Or.inl ⟨away ne,by simp [tree,previous,ne]⟩
      · exact Or.inr ⟨away ne,by simp [tree,previous,ne]⟩
#print axioms joins
end WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
