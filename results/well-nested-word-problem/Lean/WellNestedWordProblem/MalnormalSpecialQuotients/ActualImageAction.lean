import WellNestedWordProblem.MalnormalSpecialQuotients.EllipticSplitting

/-! The image of a hierarchy group acts on the tree of kernel
orbits. This formulation gives the stabilizers as subgroups of
the actual image and identifies both kinds of orbits. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open SimpleGraph
variable {G A V:Type} [Group G] [Group A] [MulAction G V] {X:SimpleGraph V}

structure SplittingImage (ρ:G→*A) (X:SimpleGraph V) : Prop where
  data_exists :
    ∃ _ : MulAction A (Orbit ρ.ker V),
      (quotientGraph ρ.ker X).IsTree ∧ WithoutInversions A (quotientGraph ρ.ker X) ∧
      (∀q:A,∀{u v},(quotientGraph ρ.ker X).Adj u v → (quotientGraph ρ.ker X).Adj (q•u) (q•v)) ∧
      (∀(g:G) (x:V),ρ g • vertex ρ.ker x=vertex ρ.ker (g•x)) ∧
      (∀x:V,(MulAction.stabilizer G x).map ρ=MulAction.stabilizer A (vertex ρ.ker x)) ∧
      (∀x y:V,X.Adj x y → (MulAction.stabilizer G x⊓MulAction.stabilizer G y).map ρ=
          MulAction.stabilizer A (vertex ρ.ker x)⊓MulAction.stabilizer A (vertex ρ.ker y)) ∧
      (∀x y:V,(∃q:A,q•vertex ρ.ker x=vertex ρ.ker y) ↔ ∃g:G,g•x=y) ∧
      (∀x y a b:V,X.Adj x y → X.Adj a b →
        ((∃q:A,q•vertex ρ.ker x=vertex ρ.ker a ∧ q•vertex ρ.ker y=vertex ρ.ker b) ↔
          ∃g:G,g•x=a ∧ g•y=b))

theorem splitting_image (ρ:G→*A) (onto:Function.Surjective ρ) (tree:X.IsTree) (o:V)
    (mv:∀g:G,∀{x y},X.Adj x y→X.Adj (g•x) (g•y)) (safe:WithoutInversions G X)
    (elliptic:Subgroup.closure {g:ρ.ker | ∃v:V,g•v=v}=⊤) : SplittingImage ρ X := by
  let N := ρ.ker
  let _ := action (V:=V) N
  let e := QuotientGroup.quotientKerEquivOfSurjective ρ onto
  let act := MulAction.compHom (Orbit N V) e.symm.toMonoidHom
  let _ := act
  have image (g:G) : e.symm (ρ g)=QuotientGroup.mk' N g := e.symm_apply_eq.mpr rfl
  have transport (q:A) (x:Orbit N V) : q•x=e.symm q•x := rfl
  have ev (g:G) (x:V) : ρ g • vertex N x=vertex N (g•x) := by rw [transport,image]; rfl
  have eq (q:G⧸N) : ∀p:G, e.symm (ρ p)=q ↔ ρ p=e q := fun p=>e.symm_apply_eq
  have lift_orbit {x y:V} (g:G) (hit:vertex N (g•x)=vertex N y) : ∃k:G,k•x=y := by
    obtain ⟨n,hn⟩ := Quotient.exact hit
    have h : n.val•y=g•x := hn
    exact ⟨n.val⁻¹*g,by rw [mul_smul,←h,inv_smul_smul]⟩
  refine ⟨act,quotient_tree tree o (fun n:N=>mv n.val) elliptic,?_,?_,ev,?_,?_,?_,?_⟩
  · intro q x y adj left right
    exact inversions N tree o mv elliptic safe (e.symm q) adj left right
  · intro q x y adj
    exact preserves N mv (e.symm q) adj
  · intro x
    ext q
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact MulAction.mem_stabilizer_iff.mpr ((ev g x).trans (congrArg _ (MulAction.mem_stabilizer_iff.mp hg)))
    · intro hg
      have h : e.symm q ∈ MulAction.stabilizer (G⧸N) (vertex N x) := hg
      rw [←vertex_stabilizer N x] at h
      obtain ⟨g,hg,same⟩ := h
      exact ⟨g,hg,e.symm.injective ((image g).trans same)⟩
  · intro x y edge
    ext q
    constructor
    · rintro ⟨g,⟨hx,hy⟩,rfl⟩
      exact ⟨(ev g x).trans (congrArg _ (MulAction.mem_stabilizer_iff.mp hx)),
        (ev g y).trans (congrArg _ (MulAction.mem_stabilizer_iff.mp hy))⟩
    · intro hg
      have h : e.symm q∈MulAction.stabilizer (G⧸N) (vertex N x)⊓MulAction.stabilizer (G⧸N) (vertex N y) := hg
      rw [←edge_stabilizer N tree o mv elliptic edge] at h
      obtain ⟨g,hg,same⟩ := h
      exact ⟨g,hg,e.symm.injective ((image g).trans same)⟩
  · intro x y
    constructor
    · rintro ⟨q,hq⟩
      obtain ⟨g,rfl⟩ := onto q
      exact lift_orbit g ((ev g x).symm.trans hq)
    · rintro ⟨g,rfl⟩
      exact ⟨ρ g,ev g x⟩
  · intro x y a b edge adj
    constructor
    · rintro ⟨q,hx,hy⟩
      obtain ⟨g,rfl⟩ := onto q
      obtain ⟨k,h,a'⟩ := oriented_edge_lift tree o (fun n:N=>mv n.val) elliptic (mv g edge) adj
        (hx.symm.trans (ev g x)) (hy.symm.trans (ev g y))
      exact ⟨k.val*g,by rw [mul_smul]; exact h,by rw [mul_smul]; exact a'⟩
    · rintro ⟨g,rfl,rfl⟩
      exact ⟨ρ g,ev g x,ev g y⟩

#print axioms splitting_image
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

