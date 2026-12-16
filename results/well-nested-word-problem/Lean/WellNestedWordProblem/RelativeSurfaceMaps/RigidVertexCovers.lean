import WellNestedWordProblem.RelativeSurfaceMaps.MultipleElevations

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets
variable {G R:Type} [Group G] [Finite R] (H:R→Subgroup G)
variable {J X:R→Type} [∀i,Fintype (J i)] [∀i,Fintype (X i)] [∀i,DecidableEq (X i)] [∀i,Nontrivial (X i)]
variable (w:∀i,Multiword (J i) (X i)) (f:∀i,H i≃*FreeGroup (X i))

def twoOrbits {L:Type} [Group L] (U:Subgroup L):Prop:=
  ∀(Y:Type) [MulAction L Y] (p:Y) (a:L),MulAction.stabilizer L p≤Subgroup.zpowers a →
    ∃x:L,∀h:U,h.val•p≠x•p

theorem two_orbits_of_double_cosets {L:Type} [Group L] (U:Subgroup L)
    (apart:∀a:L,∃x:L,∀(h:U)(n:ℤ),h.val*a^n≠x):twoOrbits U:=by
  intro Y _ p a cyclic
  obtain ⟨x,miss⟩:=apart a
  refine ⟨x,?_⟩
  intro h eq
  have fix_:h.val⁻¹*x∈MulAction.stabilizer L p:=by
    change (h.val⁻¹*x)•p=p
    rw [mul_smul,←eq,inv_smul_smul]
  obtain ⟨n,power⟩:=cyclic fix_
  apply miss h n
  change a^n=h.val⁻¹*x at power
  rw [power,mul_inv_cancel_left]

/-- After one finite normal cover, each rigid vertex admits every one-
elevation deletion and each original cyclic incidence yields at least two
distinct incidences. The statement holds in simultaneous conjugate lifts
and remains valid after any further (possibly nonnormal) finite cover. -/
theorem rigid_vertex_covers (F:Subgroup G) [F.FiniteIndex] [IsFreeGroup F] (fg:∀i,(H i).FG)
    (min:∀i,Minimal (w i)) (ns:∀i,¬HasFreeSplitting (w i)) (na:∀i,¬RelativeAmalgam (w i))
    (nh:∀i,¬RelativeHNN (w i)) (np:∀i,¬PantsRows (w i)):
    ∃N:FiniteIndexNormalSubgroup G,∀(M:Subgroup G) [M.FiniteIndex],M≤N.toSubgroup →
      ∀(i:R)(g:G),let inc:=((MulAut.conj g).toMonoidHom.comp (vertexIn H f i))
      let U:=M.comap inc
      twoOrbits U ∧ ∀(t:Tag (w i))(q:Sheet U),¬splitAfter (w i) U t q:=by
  classical
  obtain ⟨N₁,all₁⟩:=simultaneous_clean H w f F fg min ns na nh np
  choose K normal finite split using fun i:R=>two_elevations (X i)
  let K' (i:R):Subgroup (H i):=(K i).comap (f i).toMonoidHom
  letI (i:R):(K' i).FiniteIndex:=inferInstanceAs ((K i).comap (f i).toMonoidHom).FiniteIndex
  obtain ⟨N₂,all₂⟩:=WellNestedWordProblem.CubicalGeometry.Schreier.incidence_kernels F H fg K'
  refine ⟨N₁⊓N₂,?_⟩
  intro M _ sub i g inc U
  have one:M≤N₁.toSubgroup:=fun _ hx=>(sub hx).1
  have two:M≤N₂.toSubgroup:=fun _ hx=>(sub hx).2
  refine ⟨two_orbits_of_double_cosets U (split i U ?_),all₁ M one i g⟩
  intro x hx
  have mem:inc x∈N₂.toSubgroup:=two hx
  have back:vertexIn H f i x∈N₂.toSubgroup:=by
    have undo:=N₂.isNormal'.conj_mem (inc x) mem g⁻¹
    simpa [inc,mul_assoc] using undo
  have deep:=all₂ i ((f i).symm x) back
  change f i ((f i).symm x)∈K i at deep
  simpa using deep

#print axioms rigid_vertex_covers
end WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
