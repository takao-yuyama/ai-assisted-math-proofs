import WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.Geometry.TreeSplitting WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] (t:Rooted V) (W:V→Type) (l:∀v,Rooted (W v)) (p:(e:Upper t)→W (t.parent e.val))

theorem fiber_connected (v:V):((graph (tree t W l p)).induce (Sigma.fst ⁻¹' {v})).Preconnected:=by
  let embed (w:W v):(Sigma.fst ⁻¹' {v}:Set (Node W)):=⟨⟨v,w⟩,rfl⟩
  let inclusion:(graph (l v))→g((graph (tree t W l p)).induce (Sigma.fst ⁻¹' {v})):=
    {toFun:=embed,map_rel':=fun h=>(joins t W l p).mpr (.within v h)}
  have onto:Function.Surjective embed:=by
    rintro ⟨⟨u,w⟩,eq⟩
    change u=v at eq
    subst u
    exact ⟨w,rfl⟩
  intro x y
  obtain ⟨u,rfl⟩:=onto x;obtain ⟨w,rfl⟩:=onto y
  exact ((is_tree (l v)).connected.preconnected u w).map inclusion

theorem bridge_eq (e:Upper t) {x y:Node W} (adj:(tree t W l p).Adj x y) (source:x.1=e.val) (target:y.1=t.parent e.val):
    x=upperEnd t W l e ∧ y=lowerEnd t W p e:=by
  have ne:e.val≠t.parent e.val:=by intro h;have:=t.lower _ e.property;rw [←h] at this;omega
  cases (joins t W l p).mp adj with
  | within v localAdj=>exact (ne (source.symm.trans target)).elim
  | down f=>
    have eq:f=e:=Subtype.ext source
    subst f
    exact ⟨rfl,rfl⟩
  | up f=>exact (no_cycle t (u:=f) (v:=e) source target.symm).elim

variable {t W l p} (a:Action G V t) (b:Action G (Node W) (tree t W l p))
variable (equivariant:∀(g:G) (x:Node W),(b.act g x).1=a.act g x.1)
include equivariant in
/-- The stabilizer of an old geometric edge is exactly the stabilizer
of the connecting edge in the refined tree, with both endpoints fixed. -/
theorem bridge_fix (e:Upper t):
    Fix a e.val ⊓ Fix a (t.parent e.val)=Fix b (upperEnd t W l e) ⊓ Fix b (lowerEnd t W p e):=by
  ext g
  constructor
  · rintro ⟨h,k⟩
    have lifted:=b.edge g ((joins t W l p).mpr (Join.down e))
    exact bridge_eq t W l p e lifted ((equivariant g _).trans h) ((equivariant g _).trans k)
  · rintro ⟨h,k⟩
    exact ⟨(equivariant g _).symm.trans (congrArg Sigma.fst h),(equivariant g _).symm.trans (congrArg Sigma.fst k)⟩

include equivariant in
theorem strict_at (v:V) (localSplit:∀w:W v,¬Fix a v≤Fix b ⟨v,w⟩):
    (∀H,Refinement.Elliptic b H→Refinement.Elliptic a H) ∧
      Refinement.Elliptic a (Fix a v) ∧ ¬Refinement.Elliptic b (Fix a v):=by
  apply Refinement.strict a b Sigma.fst equivariant v ⟨⟨v,(l v).root⟩,rfl⟩ (fiber_connected t W l p v)
  rintro ⟨u,w⟩ eq
  change u=v at eq
  subst u
  exact localSplit w

#print axioms bridge_fix
#print axioms strict_at
end WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
