import WellNestedWordProblem.CubicalGeometry.VertexQuotients

/-! A finite cover of a virtually free group induces a refinement of any
finite collection of prescribed covers of finitely generated incident
subgroups. The prescribed subgroups of finite index may be nonnormal. -/
namespace WellNestedWordProblem.CubicalGeometry.Schreier
variable {G : Type} [Group G]

private noncomputable def meet {I : Type} [Finite I] (N : I → FiniteIndexNormalSubgroup G) :
    FiniteIndexNormalSubgroup G := by
  let L := ⨅ i, (N i).toSubgroup
  let _ : L.FiniteIndex := Subgroup.finiteIndex_iInf fun i => (N i).isFiniteIndex'
  let _ : L.Normal := ⟨fun g hg x => Subgroup.mem_iInf.mpr fun i =>
    (N i).isNormal'.conj_mem g (Subgroup.mem_iInf.mp hg i) x⟩
  exact FiniteIndexNormalSubgroup.ofSubgroup L

private theorem meet_le {I : Type} [Finite I] (N : I → FiniteIndexNormalSubgroup G) (i : I) :
    (meet N).toSubgroup ≤ (N i).toSubgroup := iInf_le _ i

theorem incidence_kernel (F : Subgroup G) [F.FiniteIndex] [IsFreeGroup F]
    (H : Subgroup G) (fg : H.FG) (K : Subgroup H) [K.FiniteIndex] :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ h : H, h.val ∈ N → h ∈ K := by
  classical
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr fg
  let lifted := K.map H.subtype
  let e := K.equivMapOfInjective H.subtype Subtype.coe_injective
  have lifted_fg : lifted.FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)
  have separates (q : H ⧸ K) : ∃ N : FiniteIndexNormalSubgroup G,
      q ≠ QuotientGroup.mk (1:H) → ∀ k : K, k.val.val⁻¹ * q.out.val ∉ N := by
    by_cases base : q = QuotientGroup.mk (1:H)
    · exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, fun ne => (ne base).elim⟩
    have bad : q.out.val ∉ lifted := by
      rintro ⟨y, hy, eq⟩
      have mem : q.out ∈ K := (Subtype.ext eq : y = q.out) ▸ hy
      exact base (by rw [← QuotientGroup.out_eq' q]
                     exact QuotientGroup.eq.mpr (by simpa using K.inv_mem mem))
    obtain ⟨L, separate⟩ := one_coset F lifted lifted_fg q.out.val bad
    exact ⟨L, fun _ k => separate k.val.val ⟨k.val, k.property, rfl⟩⟩
  choose N separate using separates
  refine ⟨meet N, ?_⟩
  intro h hN
  by_contra outside
  let q : H ⧸ K := QuotientGroup.mk h
  have nonbase : q ≠ QuotientGroup.mk (1:H) := fun eq =>
    outside (by simpa using K.inv_mem (QuotientGroup.eq.mp eq))
  obtain ⟨k, rep⟩ := QuotientGroup.mk_out_eq_mul (s := K) h
  apply separate q nonbase k
  have local_ := (N q).isNormal'.conj_mem h.val (meet_le N q hN) k.val.val⁻¹
  change k.val.val⁻¹ * ((QuotientGroup.mk h : H ⧸ K).out.val) ∈ _
  rw [rep]
  change k.val.val⁻¹ * (h.val * k.val.val) ∈ (N q).toSubgroup
  simpa [mul_assoc] using local_

/-- One finite regular cover works for all the specified incidences. -/
theorem incidence_kernels {I : Type} [Finite I] (F : Subgroup G) [F.FiniteIndex] [IsFreeGroup F]
    (H : I → Subgroup G) (fg : ∀ i, (H i).FG) (K : ∀ i, Subgroup (H i))
    [∀ i, (K i).FiniteIndex] : ∃ N : FiniteIndexNormalSubgroup G,
    ∀ (i : I) (h : H i), h.val ∈ N → h ∈ K i := by
  choose N sub using fun i => incidence_kernel F (H i) (fg i) (K i)
  exact ⟨meet N, fun i h mem => sub i h (meet_le N i mem)⟩

#print axioms incidence_kernels
end WellNestedWordProblem.CubicalGeometry.Schreier
