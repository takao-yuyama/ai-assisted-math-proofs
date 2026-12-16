import WellNestedWordProblem.CubicalGeometry.TransportedCoverKernels

/-! Simultaneous boundary cover selection at a finite collection
of chamber orbits gives a single ambient kernel at each reference.
The equality holds for every actual boundary, including all its
conjugates within and between chambers. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {Q X C Y : Type} [Group Q] [MulAction Q X] [MulAction Q C] [MulAction Q Y]

theorem compatible_boundary_cover_kernels (chamber : X→C) (ref : X→Y)
    (chamberMoves : ∀ (g : Q) x,chamber (g • x)=g • chamber x)
    (refMoves : ∀ (g : Q) x,ref (g • x)=g • ref x)
    (chamberOrbits : Finite (Orbit Q C))
    (refFinite : ∀ x,Finite {y : X // ref y=ref x})
    (deep : ∀ c : Orbit Q C,
      let A := MulAction.stabilizer Q c.out
      ∃ (I : Type) (_ : Finite I) (rep : I→X),
        (∀ i,chamber (rep i)=c.out) ∧
        (∀ x,chamber x=c.out → ∃ i,∃ a : A,a.val • rep i=x) ∧
        let H (i : I) := (MulAction.stabilizer Q (rep i)).subgroupOf A
        ∃ U : ∀ i,FiniteIndexNormalSubgroup (H i),∀ N : ∀ i,Subgroup (H i),
          (∀ i,(N i).Normal) → (∀ i,(N i).FiniteIndex) → (∀ i,N i≤(U i).toSubgroup) →
          ∃ K : FiniteIndexNormalSubgroup A,∀ i,K.toSubgroup.comap (H i).subtype=N i) :
    ∃ (K : ∀ c : Orbit Q C,FiniteIndexNormalSubgroup (MulAction.stabilizer Q c.out))
      (T : ∀ r : Orbit Q Y,FiniteIndexNormalSubgroup (MulAction.stabilizer Q r.out)),
      ∀ x,ambientCoverKernel Q K (chamber x)⊓MulAction.stabilizer Q x=
        ambientCoverKernel Q T (ref x) := by
  classical
  let _ : Finite (Orbit Q C) := chamberOrbits
  let _ := Fintype.ofFinite (Orbit Q C)
  choose I finiteI rep atCh hit extends_ using deep
  let _ (c : Orbit Q C) := @Fintype.ofFinite (I c) (finiteI c)
  let A (c : Orbit Q C) := MulAction.stabilizer Q c.out
  let H (c : Orbit Q C) (i : I c) := (MulAction.stabilizer Q (rep c i)).subgroupOf (A c)
  let target (c : Orbit Q C) (i : I c) := ref (rep c i)
  let r (c : Orbit Q C) (i : I c) := vertexClass Q (target c i)
  let B (j : Orbit Q Y) := MulAction.stabilizer Q j.out
  let atRef (c : Orbit Q C) (i : I c) : H c i→*MulAction.stabilizer Q (target c i) :=
    { toFun := fun h=>⟨h.val.val,equivariant_stabilizer_le ref refMoves (rep c i) h.property⟩
      map_one' := rfl
      map_mul' := fun _ _=>rfl }
  let e (c : Orbit Q C) (i : I c) :
      MulAction.stabilizer Q (target c i) ≃* B (r c i) :=
    (stabilizerConjugation Q (vertexTransport Q (target c i)) (vertex_transport_smul Q (target c i))).symm
  let f (c : Orbit Q C) (i : I c) : H c i→*B (r c i) :=
    (e c i).toMonoidHom.comp (atRef c i)
  have inj (c : Orbit Q C) (i : I c) : Function.Injective (f c i) := by
    intro x y eq
    have same : atRef c i x=atRef c i y := (e c i).injective eq
    refine Subtype.ext (Subtype.ext ?_)
    exact congrArg (fun z : MulAction.stabilizer Q (target c i)=>z.val) same
  have finite (c : Orbit Q C) (i : I c) : (f c i).range.FiniteIndex := by
    have original : (atRef c i).range=
        (MulAction.stabilizer Q (rep c i)).subgroupOf (MulAction.stabilizer Q (target c i)) := by
      ext h
      constructor
      · rintro ⟨g,rfl⟩
        exact g.property
      · intro hfix
        have hCh : h.val∈A c := by
          change h.val∈MulAction.stabilizer Q c.out
          rw [←atCh c i]
          exact equivariant_stabilizer_le chamber chamberMoves (rep c i) hfix
        exact ⟨⟨⟨h.val,hCh⟩,hfix⟩,Subtype.ext rfl⟩
    refine ⟨?_⟩
    change ((e c i).toMonoidHom.comp (atRef c i)).range.index≠0
    have onto : (e c i).toMonoidHom.range=⊤ := MonoidHom.range_eq_top.mpr (e c i).surjective
    rw [MonoidHom.range_comp,Subgroup.index_map_of_injective _ (e c i).injective,
      onto,Subgroup.index_top,mul_one,original]
    exact (stabilizer_finite_index_in_reference ref refMoves (rep c i) (refFinite _)).index_ne_zero
  obtain ⟨T,_,extend⟩ := common_reference_boundary_covers
    (R:=Orbit Q Y) (A:=fun c=>A c) (B:=fun j=>B j) H r f inj finite extends_
  obtain ⟨K,agrees⟩ := extend T (fun _=>le_rfl)
  refine ⟨K,T,?_⟩
  have atChosen (c : Orbit Q C) (i : I c) :
      ambientCoverKernel Q K (chamber (rep c i))⊓MulAction.stabilizer Q (rep c i)=
        ambientCoverKernel Q T (ref (rep c i)) := by
    ext g
    rw [atCh c i,ambient_cover_kernel_at_representative Q K]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,fixed⟩
      let h : H c i := ⟨a,fixed⟩
      have mapped : f c i h∈(T (r c i)).toSubgroup := by
        rw [←agrees c i]
        exact ⟨h,ha,rfl⟩
      have fixedRef := equivariant_stabilizer_le ref refMoves (rep c i) fixed
      have align : f c i h=vertexCocycle Q a.val (ref (rep c i)) := by
        apply Subtype.ext
        exact (vertex_cocycle_of_fixed fixedRef).symm
      exact (mem_ambient_cover_kernel Q T _ _ fixedRef).mpr (align ▸ mapped)
    · intro hg
      have fixed := ambient_cover_kernel_le Q T _ hg
      have hg' := (mem_ambient_cover_kernel Q T _ _ fixed).mp hg
      rw [←agrees c i] at hg'
      obtain ⟨h,used,match_⟩ := hg'
      have read := congrArg (fun s : B (r c i)=>s.val) match_
      rw [vertex_cocycle_of_fixed fixed] at read
      change (vertexTransport Q (target c i))⁻¹*h.val.val*vertexTransport Q (target c i)=
        (vertexTransport Q (target c i))⁻¹*g*vertexTransport Q (target c i) at read
      have eq : h.val.val=g := (mul_left_cancel (mul_right_cancel read))
      exact ⟨⟨h.val,used,eq⟩,eq ▸ h.property⟩
  intro x
  let c := vertexClass Q (chamber x)
  let a := vertexTransport Q (chamber x)
  have place : chamber (a⁻¹ • x)=c.out := by
    rw [chamberMoves,←vertex_transport_smul Q (chamber x),inv_smul_smul]
  obtain ⟨i,b,eq⟩ := hit c (a⁻¹ • x) place
  let g := a*b.val
  have actual : g • rep c i=x := by
    change (a*b.val) • rep c i=x
    rw [mul_smul,eq,smul_inv_smul]
  rw [←actual,chamberMoves,refMoves]
  ext q
  have undo : g*(g⁻¹*q*g)*g⁻¹=q := by group
  have left := ambient_cover_kernel_moves Q K g (g⁻¹*q*g) (chamber (rep c i))
  have right := ambient_cover_kernel_moves Q T g (g⁻¹*q*g) (ref (rep c i))
  rw [undo] at left right
  have st : q∈MulAction.stabilizer Q (g • rep c i) ↔
      (g⁻¹*q*g)∈MulAction.stabilizer Q (rep c i) := by
    change q • (g • rep c i)=g • rep c i ↔ (g⁻¹*q*g) • rep c i=rep c i
    simp only [mul_smul]
    constructor
    · intro h
      rw [h,inv_smul_smul]
    · intro h
      have pull := congrArg (g • ·) h
      simpa only [smul_inv_smul] using pull
  have agreesAt := SetLike.ext_iff.mp (atChosen c i) (g⁻¹*q*g)
  exact (and_congr left st).trans (agreesAt.trans right.symm)

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.compatible_boundary_cover_kernels
