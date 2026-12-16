import WellNestedWordProblem.CubicalGeometry.RegularPeripheralCovers

namespace WellNestedWordProblem.CubicalGeometry.Gluing
variable {G J:Type} [Group G] {I:J→Type} [∀j,Fintype (I j)] {B:J→Type} [∀j,Group (B j)]

/-- All incidences over the same face orbifold induce the very same
regular subgroup of its fundamental group. The regular subgroup
can be made arbitrarily small simultaneously on every component. -/
theorem synchronized_face_covers (H:((j:J)×I j)→Subgroup G) (e:∀j (i:I j),H ⟨j,i⟩→*B j)
    (inj:∀j i,Function.Injective (e j i)) (fi:∀j i,(e j i).range.FiniteIndex)
    (deep:∃U:(a:(j:J)×I j)→FiniteIndexNormalSubgroup (H a),∀N:(a:(j:J)×I j)→Subgroup (H a),
      (∀a,(N a).Normal) → (∀a,(N a).FiniteIndex) → (∀a,N a≤(U a).toSubgroup) →
      ∃K:FiniteIndexNormalSubgroup G,∀a,K.toSubgroup.comap (H a).subtype=N a):
    ∃T:(j:J)→FiniteIndexNormalSubgroup (B j),
      (∀j i,(T j).toSubgroup≤(e j i).range) ∧
      ∀M:(j:J)→FiniteIndexNormalSubgroup (B j),(∀j,(M j).toSubgroup≤(T j).toSubgroup) →
      ∃K:FiniteIndexNormalSubgroup G,∀j i,
        (K.toSubgroup.comap (H ⟨j,i⟩).subtype).map (e j i)=(M j).toSubgroup:=by
  classical
  obtain ⟨U,extend⟩:=deep
  let S (j:J) (i:I j):=(U ⟨j,i⟩).toSubgroup.map (e j i)
  have idx (j:J) (i:I j):(S j i).FiniteIndex:=by
    refine ⟨?_⟩
    rw [show (S j i).index=(U ⟨j,i⟩).toSubgroup.index*(e j i).range.index from
      Subgroup.index_map_of_injective _ (inj j i)]
    exact Nat.mul_ne_zero (U _).isFiniteIndex'.index_ne_zero (fi j i).index_ne_zero
  let cap (j:J):=⨅i,S j i
  let _ (j:J):(cap j).FiniteIndex:=Subgroup.finiteIndex_iInf (idx j)
  let T (j:J):=FiniteIndexNormalSubgroup.ofSubgroup (cap j).normalCore
  have inside (j:J) (i:I j):(T j).toSubgroup≤S j i:=(cap j).normalCore_le.trans (iInf_le _ i)
  have ranges (j:J) (i:I j):(T j).toSubgroup≤(e j i).range:=(inside j i).trans (Subgroup.map_le_range ..)
  refine ⟨T,ranges,?_⟩
  intro M under
  let N (a:(j:J)×I j):=(M a.1).toSubgroup.comap (e a.1 a.2)
  have small (a):N a≤(U a).toSubgroup:=by
    intro h mem
    obtain ⟨x,hx,same⟩:=inside a.1 a.2 (under a.1 mem)
    exact inj a.1 a.2 same ▸ hx
  obtain ⟨K,match_⟩:=extend N (fun _=>inferInstance) (fun _=>inferInstance) small
  refine ⟨K,?_⟩
  intro j i
  rw [match_]
  exact Subgroup.map_comap_eq_self ((under j).trans (ranges j i))

#print axioms synchronized_face_covers
end WellNestedWordProblem.CubicalGeometry.Gluing
