import WellNestedWordProblem.CubicalGeometry.CommonReferenceCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates

/-! Transport normal cover kernels from orbit representatives
to the actual chamber and reference stabilizers. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {Q X Y : Type} [Group Q] [MulAction Q X] [MulAction Q Y]

theorem equivariant_stabilizer_le (f : X→Y) (moves : ∀ (g : Q) x,f (g • x)=g • f x) (x : X) :
    MulAction.stabilizer Q x≤MulAction.stabilizer Q (f x) := by
  intro g fixed
  change g • f x=f x
  rw [←moves,show g • x=x from fixed]

theorem stabilizer_finite_index_in_reference (f : X→Y)
    (moves : ∀ (g : Q) x,f (g • x)=g • f x)
    (x : X) (finite : Finite {z : X // f z=f x}) :
    ((MulAction.stabilizer Q x).subgroupOf (MulAction.stabilizer Q (f x))).FiniteIndex := by
  let A := MulAction.stabilizer Q (f x)
  let st := MulAction.stabilizer A x
  have same : st=(MulAction.stabilizer Q x).subgroupOf A := by ext g; rfl
  rw [←same]
  let _ : Finite {z : X // f z=f x} := finite
  have fin : Finite (MulAction.orbit A x) := by
    refine Finite.of_injective (fun z : MulAction.orbit A x=> (⟨z.val,?_⟩ : {z : X // f z=f x})) ?_
    · obtain ⟨g,h⟩ := z.property
      rw [←h]
      change f (g.val • x)=f x
      rw [moves]
      exact g.property
    · intro a b eq
      exact Subtype.ext (congrArg (fun v : {z : X // f z=f x}=>v.val) eq)
  let _ : Finite (MulAction.orbit A x) := fin
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer A x))

variable (Q)

def stabilizerConjugation {x y : X} (g : Q) (atY : g • x=y) :
    MulAction.stabilizer Q x ≃* MulAction.stabilizer Q y where
  toFun a := ⟨g*a.val*g⁻¹,by
    have fix : a.val • x=x := a.property
    change (g*a.val*g⁻¹) • y=y
    rw [←atY,mul_smul,inv_smul_smul,mul_smul,fix]⟩
  invFun b := ⟨g⁻¹*b.val*g,by
    have fix : b.val • y=y := b.property
    change (g⁻¹*b.val*g) • x=x
    rw [mul_smul,atY,mul_smul,fix,←atY,inv_smul_smul]⟩
  left_inv a := Subtype.ext (by change g⁻¹*(g*a.val*g⁻¹)*g=a.val; group)
  right_inv b := Subtype.ext (by change g*(g⁻¹*b.val*g)*g⁻¹=b.val; group)
  map_mul' a b := Subtype.ext (by change g*(a.val*b.val)*g⁻¹=(g*a.val*g⁻¹)*(g*b.val*g⁻¹); group)

def coverKernelAt (K : ∀ i : Orbit Q X,FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out))
    (x : X) : FiniteIndexNormalSubgroup (MulAction.stabilizer Q x) :=
  let e := stabilizerConjugation Q (vertexTransport Q x) (vertex_transport_smul Q x)
  FiniteIndexNormalSubgroup.ofSubgroup ((K (vertexClass Q x)).toSubgroup.comap e.symm.toMonoidHom)

def ambientCoverKernel (K : ∀ i : Orbit Q X,FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out))
    (x : X) : Subgroup Q :=
  (coverKernelAt Q K x).toSubgroup.map (MulAction.stabilizer Q x).subtype

theorem ambient_cover_kernel_le (K : ∀ i : Orbit Q X,FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out))
    (x : X) : ambientCoverKernel Q K x≤MulAction.stabilizer Q x :=
  fun _ ⟨_,_,read⟩=>read ▸ Subtype.property _

theorem mem_ambient_cover_kernel (K : ∀ i : Orbit Q X,FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out))
    (x : X) (g : Q) (fix : g • x=x) :
    g∈ambientCoverKernel Q K x ↔
      vertexCocycle Q g x∈(K (vertexClass Q x)).toSubgroup := by
  let h : MulAction.stabilizer Q x := ⟨g,fix⟩
  have conjEq :
      (stabilizerConjugation Q (vertexTransport Q x) (vertex_transport_smul Q x)).symm h=
        vertexCocycle Q g x :=
    Subtype.ext (vertex_cocycle_of_fixed fix).symm
  have mem : h∈(coverKernelAt Q K x).toSubgroup ↔
      vertexCocycle Q g x∈(K (vertexClass Q x)).toSubgroup := by
    change (stabilizerConjugation Q (vertexTransport Q x) (vertex_transport_smul Q x)).symm h∈
      (K (vertexClass Q x)).toSubgroup ↔ vertexCocycle Q g x∈(K (vertexClass Q x)).toSubgroup
    rw [conjEq]
  refine ⟨?_,fun hg=>⟨h,mem.mpr hg,rfl⟩⟩
  rintro ⟨u,hu,eq⟩
  exact mem.mp (show h∈(coverKernelAt Q K x).toSubgroup from (Subtype.ext eq : u=h) ▸ hu)

private theorem transported_stabilizer_val {i j : Orbit Q X} (eq : i=j)
    (u : MulAction.stabilizer Q i.out) :
    (show MulAction.stabilizer Q j.out from eq ▸ u).val=u.val := by
  cases eq
  rfl

private theorem transported_stabilizer_mem
    (K : ∀ i : Orbit Q X,FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out))
    {i j : Orbit Q X} (eq : i=j) (u : MulAction.stabilizer Q i.out) :
    u∈(K i).toSubgroup ↔ (show MulAction.stabilizer Q j.out from eq ▸ u)∈(K j).toSubgroup := by
  cases eq
  rfl

theorem ambient_cover_kernel_at_representative
    (K : ∀ i : Orbit Q X,FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out))
    (i : Orbit Q X) :
    ambientCoverKernel Q K i.out=(K i).toSubgroup.map (MulAction.stabilizer Q i.out).subtype := by
  ext g
  by_cases fix : g • i.out=i.out
  · rw [mem_ambient_cover_kernel Q K i.out g fix]
    let h : MulAction.stabilizer Q i.out := ⟨g,fix⟩
    have c : vertexClass Q i.out=i := Quotient.out_eq i
    have atI : vertexTransport Q i.out • i.out=i.out := by
      have wanted := vertex_transport_smul Q i.out
      rwa [c] at wanted
    let a : MulAction.stabilizer Q i.out := ⟨vertexTransport Q i.out,atI⟩
    let v := vertexCocycle Q g i.out
    have moved : (show MulAction.stabilizer Q i.out from c ▸ v)=a⁻¹*h*a := by
      apply Subtype.ext
      rw [transported_stabilizer_val Q c v]
      exact vertex_cocycle_of_fixed fix
    rw [transported_stabilizer_mem Q K c v,moved]
    have original : g∈(K i).toSubgroup.map (MulAction.stabilizer Q i.out).subtype ↔
        h∈(K i).toSubgroup := by
      refine ⟨?_,fun u=>⟨h,u,rfl⟩⟩
      rintro ⟨b,mem,same⟩
      exact (Subtype.ext same : b=h) ▸ mem
    rw [original]
    let normal : (K i).toSubgroup.Normal := inferInstance
    refine ⟨fun mem=>?_,fun mem=>?_⟩
    · have pull := normal.conj_mem _ mem a
      have eq : a*(a⁻¹*h*a)*a⁻¹=h := by group
      rwa [eq] at pull
    · have push := normal.conj_mem _ mem a⁻¹
      rwa [inv_inv] at push
  · refine ⟨fun h=>(fix (ambient_cover_kernel_le Q K i.out h)).elim,?_⟩
    rintro ⟨h,_,rfl⟩
    exact (fix h.property).elim

theorem ambient_cover_kernel_moves (K : ∀ i : Orbit Q X,FiniteIndexNormalSubgroup (MulAction.stabilizer Q i.out))
    (a g : Q) (x : X) :
    a*g*a⁻¹∈ambientCoverKernel Q K (a • x) ↔ g∈ambientCoverKernel Q K x := by
  have stabilizes : (a*g*a⁻¹) • (a • x)=a • x ↔ g • x=x := by
    rw [mul_smul,inv_smul_smul,mul_smul]
    exact (MulAction.injective a).eq_iff
  by_cases fix : g • x=x
  · rw [mem_ambient_cover_kernel Q K (a • x) (a*g*a⁻¹) (stabilizes.mpr fix),
      mem_ambient_cover_kernel Q K x g fix]
    let j := vertexClass Q x
    let c := vertexCocycle Q a x
    let v := vertexCocycle Q g x
    let w := vertexCocycle Q (a*g*a⁻¹) (a • x)
    have same : vertexClass Q (a • x)=j := vertex_class_smul Q a x
    let w' : MulAction.stabilizer Q j.out := same ▸ w
    have wa : w'.val=w.val := transported_stabilizer_val Q same w
    have read : w'=c*v*c⁻¹ := by
      apply Subtype.ext
      rw [wa]
      change w.val=c.val*v.val*c.val⁻¹
      rw [show w.val=(vertexTransport Q (a • x))⁻¹*(a*g*a⁻¹)*vertexTransport Q (a • x) from
        vertex_cocycle_of_fixed (stabilizes.mpr fix),show v.val=(vertexTransport Q x)⁻¹*g*vertexTransport Q x from
        vertex_cocycle_of_fixed fix]
      change (vertexTransport Q (a • x))⁻¹*(a*g*a⁻¹)*vertexTransport Q (a • x)=
        ((vertexTransport Q (a • x))⁻¹*a*vertexTransport Q x)*
          ((vertexTransport Q x)⁻¹*g*vertexTransport Q x)*
          ((vertexTransport Q (a • x))⁻¹*a*vertexTransport Q x)⁻¹
      group
    have mw : w∈(K (vertexClass Q (a • x))).toSubgroup ↔ w'∈(K j).toSubgroup :=
      transported_stabilizer_mem Q K same w
    change w∈_ ↔ v∈_
    rw [mw,read]
    let normal : (K j).toSubgroup.Normal := inferInstance
    constructor
    · intro h
      have pull := normal.conj_mem _ h c⁻¹
      have eq : c⁻¹*(c*v*c⁻¹)*(c⁻¹)⁻¹=v := by group
      rwa [eq] at pull
    · intro h
      exact normal.conj_mem _ h c
  · refine ⟨?_,?_⟩
    · intro h
      exact (fix (stabilizes.mp (ambient_cover_kernel_le Q K _ h))).elim
    · intro h
      exact (fix (ambient_cover_kernel_le Q K _ h)).elim

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.stabilizer_finite_index_in_reference
#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.ambient_cover_kernel_moves
