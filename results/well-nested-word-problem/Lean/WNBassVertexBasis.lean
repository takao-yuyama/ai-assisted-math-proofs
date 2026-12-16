import WNBassVertexMultiwords
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {G J X:Type} [Group G]

theorem finite_support [Finite J] (w:Multiword J X) (full:FullSupport w) : Finite X := by
  classical
  let _ :=Fintype.ofFinite J
  apply WNPlane.finite_of_list (Finset.univ.toList.flatMap (fun j:J=>(w j).map Prod.fst))
  intro x; obtain ⟨j,d,hit,eq⟩:=full x
  exact List.mem_flatMap.mpr ⟨j,by simp,List.mem_map.mpr ⟨d,hit,eq⟩⟩

theorem cyclic_on_subsingleton [Subsingleton X] : IsCyclic (FreeGroup X) := by
  classical
  have generator:∃c:FreeGroup X,∀x:X,FreeGroup.of x∈Subgroup.zpowers c:=by
    by_cases non:Nonempty X
    · obtain ⟨v⟩:=non
      exact ⟨FreeGroup.of v,fun x=>Subsingleton.elim x v ▸ Subgroup.mem_zpowers _⟩
    · exact ⟨1,fun x=>(non ⟨x⟩).elim⟩
  obtain ⟨c,hc⟩:=generator
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨c,top_unique ?_⟩
  rw [←FreeGroup.closure_range_of X]
  exact (Subgroup.closure_le _).mpr (fun _ h=>by obtain ⟨x,rfl⟩:=h; exact hc x)

theorem many_basis (u:G≃*FreeGroup X) (non:¬IsMulCommutative G) : Nontrivial X := by
  rcases subsingleton_or_nontrivial X with small|big
  · let _ :=cyclic_on_subsingleton (X:=X)
    let _ : IsCyclic G:=isCyclic_of_surjective u.symm u.symm.surjective
    exact (non inferInstance).elim
  · exact big

variable {V T:Type} {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a)
theorem finite_basis [Nontrivial X] (u:Fix a (d.point o)≃*FreeGroup X)
    (no:NoInversion a) (fin:FiniteEdgeOrbits a) (cyclic:CyclicEdges a)
    {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) (one:OneEnded ev) : Finite X := by
  classical
  let _ : Finite (EdgeClass a):=finite_edge_classes fin
  obtain ⟨z,span⟩:=rim_generators d cyclic
  let w:=multiword d o z u
  have irred:¬HasFreeSplitting w:=nonsplit d o z u no span m one
  exact finite_support w (support_of_nonsplit (fun h=>irred (free_splitting (Represents.refl w) h)))

#print axioms finite_basis
end WellNestedWordProblem.BassSerre.CyclicVertex
