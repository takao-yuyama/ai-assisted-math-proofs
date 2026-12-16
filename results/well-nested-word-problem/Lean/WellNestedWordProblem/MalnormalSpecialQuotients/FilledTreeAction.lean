import WellNestedWordProblem.MalnormalSpecialQuotients.QuotientTree
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The quotient group acts on the quotient tree and the vertex
and edge stabilizers are precisely the images of the old ones. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open SimpleGraph
variable {G V:Type} [Group G] [MulAction G V]
variable (N:Subgroup G) [N.Normal]

private def move (g:G) : Orbit N V→Orbit N V :=
  Quotient.map (g • ·) (by
    intro a b e
    obtain ⟨n,hn⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp e)
    let k : N := ⟨g*n.val*g⁻¹,(inferInstance : N.Normal).conj_mem _ n.property g⟩
    refine ⟨k,?_⟩
    change (g*n.val*g⁻¹) • (g•b)=g•a
    have eq : n.val • b=a := hn
    simp [mul_smul,eq])

private def shift : G→*Equiv.Perm (Orbit N V) where
  toFun g := {
    toFun := move N g
    invFun := move N g⁻¹
    left_inv := fun u=> Quotient.inductionOn u (fun z=>congrArg (vertex N) (inv_smul_smul g z))
    right_inv := fun u=> Quotient.inductionOn u (fun z=>congrArg (vertex N) (smul_inv_smul g z)) }
  map_one' := Equiv.ext (fun u=>Quotient.inductionOn u (fun z=>congrArg (vertex N) (one_smul G z)))
  map_mul' g h := Equiv.ext (fun u=>Quotient.inductionOn u (fun z=>congrArg (vertex N) (mul_smul g h z)))

@[instance_reducible] def action : MulAction (G⧸N) (Orbit N V) :=
  MulAction.compHom _ (QuotientGroup.lift N (shift (V:=V) N) (by
    intro g hg
    apply Equiv.ext
    intro u
    induction u using Quotient.inductionOn with
    | h x => exact vertex_smul (V:=V) (⟨g,hg⟩:N) x))

attribute [local instance] action

theorem action_vertex (g:G) (x:V) : (QuotientGroup.mk' N g) • vertex N x=vertex N (g•x) := rfl

theorem vertex_stabilizer (x:V) : (MulAction.stabilizer G x).map (QuotientGroup.mk' N)=MulAction.stabilizer (G⧸N) (vertex N x) := by
  ext u
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact MulAction.mem_stabilizer_iff.mpr ((action_vertex N g x).trans (congrArg (vertex N) (MulAction.mem_stabilizer_iff.mp hg)))
  · obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N u
    intro hg
    obtain ⟨k,hk⟩ := Quotient.exact (MulAction.mem_stabilizer_iff.mp hg : (vertex N (g•x))=vertex N x)
    have eq : k.val • x = g • x := hk
    have fix : (k.val⁻¹*g) • x=x := by rw [mul_smul,←eq]; exact inv_smul_smul k.val x
    exact ⟨k.val⁻¹*g,MulAction.mem_stabilizer_iff.mpr fix,by simp only [map_mul,map_inv,show QuotientGroup.mk' N k.val=1 from (QuotientGroup.eq_one_iff k.val).mpr k.property,inv_one,one_mul]⟩

variable {X:SimpleGraph V}

theorem preserves (mv:∀g:G,∀{x y},X.Adj x y→X.Adj (g•x) (g•y)) (q:G⧸N) {a b:Orbit N V}
    (e:(quotientGraph N X).Adj a b) : (quotientGraph N X).Adj (q•a) (q•b) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨ne,x,y,adj,rfl,rfl⟩ := (SimpleGraph.map_adj' ..).mp e
  exact ⟨fun eq=>ne (MulAction.injective _ eq),g•x,g•y,mv g adj,rfl,rfl⟩

theorem edge_stabilizer (tree:X.IsTree) (o:V) (mv:∀g:G,∀{x y},X.Adj x y→X.Adj (g•x) (g•y))
    (elliptic:Subgroup.closure {g:N | ∃v:V,g•v=v}=⊤) {x y:V} (adj:X.Adj x y) :
    (MulAction.stabilizer G x⊓MulAction.stabilizer G y).map (QuotientGroup.mk' N)=
      MulAction.stabilizer (G⧸N) (vertex N x)⊓MulAction.stabilizer (G⧸N) (vertex N y) := by
  ext u
  constructor
  · rintro ⟨g,⟨fx,fy⟩,rfl⟩
    exact ⟨vertex_stabilizer N x ▸ ⟨g,fx,rfl⟩,vertex_stabilizer N y ▸ ⟨g,fy,rfl⟩⟩
  · obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N u
    rintro ⟨fx,fy⟩
    obtain ⟨k,ox,oy⟩ := oriented_edge_lift tree o (fun k:N=>mv k.val) elliptic adj (mv g adj)
      (MulAction.mem_stabilizer_iff.mp fx) (MulAction.mem_stabilizer_iff.mp fy)
    have ax : (k.val⁻¹*g)•x=x := by rw [mul_smul,←ox]; exact inv_smul_smul k.val x
    have ay : (k.val⁻¹*g)•y=y := by rw [mul_smul,←oy]; exact inv_smul_smul k.val y
    exact ⟨_,⟨MulAction.mem_stabilizer_iff.mpr ax,MulAction.mem_stabilizer_iff.mpr ay⟩,
      by simp only [map_mul,map_inv,show QuotientGroup.mk' N k.val=1 from (QuotientGroup.eq_one_iff k.val).mpr k.property,inv_one,one_mul]⟩

#print axioms edge_stabilizer
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
