import WellNestedWordProblem.CubicalGeometry.LinkSeparation

/-! Cliques of directions in the filling quotient lift to the corners
of one actual cube, with exactly the prescribed projected directions.
The orbit vertex of an edge is kept as part of its germ. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit Classical
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

def OrbitLinkFlag (seeds : List (Set G)) (disc : Discrete seeds) (K : Subgroup G) : Prop :=
  let _ := germAction disc
  ∀ (A : Finset (Orbit K (Germ seeds))) (e : Germ seeds), ⟦e⟧∈A →
    (∀u∈A,∀v∈A,u≠v → Edge K (germGraph seeds) u v) →
    ∃c : Finset (Orientation seeds),IsDualCube c ∧ e.base.val∈c ∧
      (∀u∈A,∃z : Germ seeds, (⟦z⟧ : Orbit K (Germ seeds))=u ∧ z.base=e.base ∧ z.tip.val∈c) ∧
      ∀z : Germ seeds,z.base=e.base → z.tip.val∈c → (⟦z⟧ : Orbit K (Germ seeds))∈A

def LiftedGermCliques (seeds:List (Set G)) (disc:Discrete seeds) (K:Subgroup G) : Prop :=
  let _:=germAction disc
  ∀(A:Finset (Orbit K (Germ seeds))) (e:Germ seeds),⟦e⟧∈A →
    (∀u∈A,∀v∈A,u≠v → Edge K (germGraph seeds) u v) →
    ∃f:A→Germ seeds,(∀u,(⟦f u⟧:Orbit K (Germ seeds))=u.val ∧ Near (germGraph seeds) e (f u)) ∧
      ∀u v,u≠v → (germGraph seeds).Adj (f u) (f v)

theorem flag_from_lifted_germs (disc : Discrete seeds) (K : Subgroup G) (lift : LiftedGermCliques seeds disc K) :
    OrbitLinkFlag seeds disc K := by
  classical
  let _ := germAction disc
  intro A e anchor clique
  obtain ⟨f,props,edges⟩ := lift A e anchor clique
  have base (u) : (f u).base=e.base := by
    rcases (props u).2 with eq|adj
    · exact congrArg Germ.base eq.symm
    · exact adj.1.symm
  let dir (u : A) : Direction e.base := ⟨(f u).tip,(base u) ▸ (f u).edge⟩
  let F := A.attach.image dir
  have full (a) (ha : a∈F) : ∃u : A,dir u=a := by
    obtain ⟨u,_,eq⟩ := Finset.mem_image.mp ha
    exact ⟨u,eq⟩
  have connected (a) (ha : a∈F) (b) (hb : b∈F) (ne : a≠b) : (linkGraph e.base).Adj a b := by
    obtain ⟨u,rfl⟩ := full a ha
    obtain ⟨v,rfl⟩ := full b hb
    have ⟨_,tips,d,away,one,two⟩ := edges u v (fun eq => ne (congrArg dir eq))
    exact ⟨ne,d,base u ▸ away,one,two⟩
  obtain ⟨c,cube,src,includes,only_⟩ := clique_cube e.base F connected
  refine ⟨c,cube,src,?_,?_⟩
  · intro u hu
    let p : A := ⟨u,hu⟩
    exact ⟨f p,(props p).1,base p,includes (dir p) (Finset.mem_image_of_mem _ (Finset.mem_attach _ p))⟩
  · intro z hb hc
    let a : Direction e.base := ⟨z.tip,hb ▸ z.edge⟩
    obtain ⟨u,eq⟩ := full a (only_ a hc)
    have same : f u=z := Germ.ext' ((base u).trans hb.symm) (congrArg Subtype.val eq)
    rw [←same,(props u).1]
    exact u.property

theorem flag_of_link_separation (disc : Discrete seeds) (K : Subgroup G) (sep : LinkSeparated seeds disc K 3) :
    OrbitLinkFlag seeds disc K := by
  let _ := germAction disc
  exact flag_from_lifted_germs disc K (lift_clique (germGraph seeds) (fun (g:K) => germ_move disc g.val) sep)

#print axioms flag_of_link_separation
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
