import WellNestedWordProblem.MalnormalSpecialQuotients.FilledTreeAction
import WellNestedWordProblem.CubicalGeometry.FillingNormalWords

/-! An actual peripheral filling preserves a splitting whenever each
peripheral subgroup is elliptic in its Bass--Serre tree. The action
of the quotient on the quotient tree has the projected stabilizers
and retains the absence of inversions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open SimpleGraph
variable {G V I : Type} [Group G] [MulAction G V] {X:SimpleGraph V}

theorem elliptic_closure (R : Set G) (at_ : ∀g∈R,∃v:V,g•v=v) :
    let N := Subgroup.normalClosure R
    Subgroup.closure {g:N | ∃v:V,g•v=v}=⊤ := by
  let N := Subgroup.normalClosure R
  let C := Subgroup.closure {g:N | ∃v:V,g•v=v}
  have covers : N≤C.map N.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨r,hr,conj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp conj
    obtain ⟨v,hv⟩ := at_ r hr
    let n : N := ⟨g*r*g⁻¹,(inferInstance : N.Normal).conj_mem r (Subgroup.subset_normalClosure hr) g⟩
    refine ⟨n,Subgroup.subset_closure ⟨g•v,?_⟩,rfl⟩
    change (g*r*g⁻¹)•(g•v)=g•v
    simp [mul_smul,hv]
  apply top_unique
  intro g _
  obtain ⟨k,hk,eq⟩ := covers g.property
  exact (Subtype.ext eq : k=g) ▸ hk

def WithoutInversions (G:Type) [Group G] [MulAction G V] (X:SimpleGraph V) :=
  ∀g:G,∀{x y},X.Adj x y → g•x=y → g•y≠x

theorem inversions (N:Subgroup G) [N.Normal] (tree:X.IsTree) (o:V)
    (mv:∀g:G,∀{x y},X.Adj x y→X.Adj (g•x) (g•y))
    (elliptic:Subgroup.closure {g:N | ∃v:V,g•v=v}=⊤) (safe:WithoutInversions G X) :
    let _:=action (V:=V) N
    WithoutInversions (G⧸N) (quotientGraph N X) := by
  let _:=action (V:=V) N
  dsimp only
  intro q u v adj left right
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨_,x,y,xy,rfl,rfl⟩ := (SimpleGraph.map_adj' ..).mp adj
  obtain ⟨k,ex,ey⟩ := oriented_edge_lift tree o (fun k:N=>mv k.val) elliptic xy (mv g xy.symm) right left
  apply safe (k.val⁻¹*g) xy
  · rw [mul_smul,←ey]; exact inv_smul_smul k.val y
  · rw [mul_smul,←ex]; exact inv_smul_smul k.val x

theorem peripheral_tree (P:I→Subgroup G) (K:(i:I)→Subgroup (P i)) (tree:X.IsTree) (o:V)
    (mv:∀g:G,∀{x y},X.Adj x y→X.Adj (g•x) (g•y)) (safe:WithoutInversions G X)
    (at_:∀i,∃x:V,∀h:P i,h.val•x=x) :
    let R : Set G := {g | ∃(i:I) (k:K i),k.val.val=g}
    let N:=Subgroup.normalClosure R
    let _:=action (V:=V) N
    (quotientGraph N X).IsTree ∧ WithoutInversions (G⧸N) (quotientGraph N X) ∧
    (∀q:G⧸N,∀{x y},(quotientGraph N X).Adj x y → (quotientGraph N X).Adj (q•x) (q•y)) ∧
    (∀x:V,(MulAction.stabilizer G x).map (QuotientGroup.mk' N)=MulAction.stabilizer (G⧸N) (vertex N x)) ∧
    ∀x y:V,X.Adj x y → (MulAction.stabilizer G x⊓MulAction.stabilizer G y).map (QuotientGroup.mk' N)=
      MulAction.stabilizer (G⧸N) (vertex N x)⊓MulAction.stabilizer (G⧸N) (vertex N y) := by
  let R : Set G := {g | ∃(i:I) (k:K i),k.val.val=g}
  let N:=Subgroup.normalClosure R
  have fixes := elliptic_closure (V:=V) R (by
    rintro _ ⟨i,k,rfl⟩; obtain ⟨x,h⟩ := at_ i; exact ⟨x,h k.val⟩)
  exact ⟨quotient_tree tree o (fun n:N=>mv n.val) fixes,inversions N tree o mv fixes safe,
    preserves N mv,vertex_stabilizer N,fun _ _ e=>edge_stabilizer N tree o mv fixes e⟩

#print axioms peripheral_tree
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
