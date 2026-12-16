import WNGraphPairRigidCleanCover
import WellNestedWordProblem.CubicalGeometry.IncidenceKernels

namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets
variable {G R:Type} [Group G] [Finite R] (H:R→Subgroup G)
variable {J X:R→Type} [∀i,Fintype (J i)] [∀i,Fintype (X i)] [∀i,DecidableEq (X i)] [∀i,Nontrivial (X i)]
variable (w:∀i,Multiword (J i) (X i)) (f:∀i,H i≃*FreeGroup (X i))

/-- The map from a rigid vertex in its chosen minimal basis into the
ambient free or virtually free group. -/
def vertexIn (i:R):FreeGroup (X i)→*G:=(H i).subtype.comp (f i).symm.toMonoidHom

/-- One actual finite normal cover cleans every rigid vertex, including
every conjugate of every lift. Arbitrary finite-index refinements of
this ambient cover retain the one-deletion conclusions. -/
theorem simultaneous_clean (F:Subgroup G) [F.FiniteIndex] [IsFreeGroup F] (fg:∀i,(H i).FG)
    (min:∀i,Minimal (w i)) (ns:∀i,¬HasFreeSplitting (w i)) (na:∀i,¬RelativeAmalgam (w i))
    (nh:∀i,¬RelativeHNN (w i)) (np:∀i,¬PantsRows (w i)):
    ∃N:FiniteIndexNormalSubgroup G,∀(M:Subgroup G) [M.FiniteIndex],M≤N.toSubgroup →
      ∀(i:R)(g:G),
      let inc:=((MulAut.conj g).toMonoidHom.comp (vertexIn H f i))
      ∀(t:Tag (w i))(q:Sheet (M.comap inc)),¬splitAfter (w i) (M.comap inc) t q:=by
  classical
  choose K normal finite noSplit using fun i=>rigid_clean_cover (w i) (min i) (ns i) (na i) (nh i) (np i)
  let K' (i:R):Subgroup (H i):=(K i).comap (f i).toMonoidHom
  letI (i:R):(K' i).FiniteIndex:=inferInstanceAs ((K i).comap (f i).toMonoidHom).FiniteIndex
  obtain ⟨N,deep⟩:=WellNestedWordProblem.CubicalGeometry.Schreier.incidence_kernels F H fg K'
  refine ⟨N,?_⟩
  intro M _ sub i g inc
  apply noSplit i (M.comap inc)
  intro x hx
  have mem:inc x∈N.toSubgroup:=sub hx
  have back:vertexIn H f i x∈N.toSubgroup:=by
    have undo:=N.isNormal'.conj_mem (inc x) mem g⁻¹
    simpa [inc,mul_assoc] using undo
  have atV:((f i).symm x).val∈N.toSubgroup:=back
  have into:=deep i ((f i).symm x) atV
  change f i ((f i).symm x)∈K i at into
  simpa using into

#print axioms simultaneous_clean
end WellNestedWordProblem.GraphPair.Whitehead.Sheets
