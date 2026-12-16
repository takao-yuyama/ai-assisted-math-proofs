import WellNestedWordProblem.CubicalGeometry.ActualOrbitActions

/-! One finite list of subgroup nonmembership tests prevents
identifications of adjacent walls, even when a pair of adjacent walls
has infinite pointwise stabilizer. -/
namespace WellNestedWordProblem.CubicalGeometry.OrbitActions
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (vertex Orbit)
variable {I G W:Type} [Group G] [MulAction G W]

theorem identifies_iff {Q:Type} [Group Q] (π:G→*Q) (sur:Function.Surjective π) (g:G) (x:W):
    vertex π.ker (g•x)=vertex π.ker x ↔ π g∈(MulAction.stabilizer G x).map π:=by
  letI:=induced (X:=W) π sur
  rw [←move π sur,←stabilizer π sur,MulAction.mem_stabilizer_iff]

theorem nearby_wall_tests (p:I→W) (cover:∀x:W,∃(i:I)(g:G),g•x=p i)
    (E:SimpleGraph W) (F:Finset (W×W)) (edges:∀x y,E.Adj x y→∃g:G,(g•x,g•y)∈F):
    ∃near:Finset (I×G),∀{Q:Type} [Group Q] (π:G→*Q),Function.Surjective π →
      (∀z∈near,π z.2∈(MulAction.stabilizer G (p z.1)).map π → z.2∈MulAction.stabilizer G (p z.1)) →
      ∀x y,E.Adj x y→vertex π.ker x≠vertex π.ker y:=by
  classical
  choose i u at_ using fun z:F=>cover z.val.1
  let mov (z:F):Prop:=∃h:G,h•p (i z)=u z•z.val.2
  let rep (z:F):G:=if h:mov z then h.choose else 1
  let test (z:F):=(i z,rep z)
  refine ⟨Finset.univ.image test,?_⟩
  intro Q _ π sur safe x y adj same
  letI:=induced (X:=W) π sur
  obtain ⟨g,hg⟩:=edges x y adj
  let z:F:=⟨(g•x,g•y),hg⟩
  have equal':vertex π.ker (u z•z.val.1)=vertex π.ker (u z•z.val.2):=by
    change vertex π.ker (u z•(g•x))=vertex π.ker (u z•(g•y))
    rw [←mul_smul,←mul_smul,←move π sur,←move π sur,same]
  rw [at_ z] at equal'
  have available:mov z:=by
    obtain ⟨n,hn⟩:=Quotient.exact equal'.symm
    exact ⟨n.val,hn⟩
  have steps:rep z•p (i z)=u z•z.val.2:=by
    simpa only [rep,dif_pos available] using available.choose_spec
  have fixes:rep z∈MulAction.stabilizer G (p (i z)):=safe _ (Finset.mem_image_of_mem test (Finset.mem_univ z))
    ((identifies_iff π sur (rep z) (p (i z))).mp (steps ▸ equal'.symm))
  have agreement:u z•z.val.1=u z•z.val.2:=(at_ z).trans ((MulAction.mem_stabilizer_iff.mp fixes).symm.trans steps)
  exact adj.ne ((MulAction.injective g) ((MulAction.injective (u z)) agreement))

#print axioms nearby_wall_tests
end WellNestedWordProblem.CubicalGeometry.OrbitActions
