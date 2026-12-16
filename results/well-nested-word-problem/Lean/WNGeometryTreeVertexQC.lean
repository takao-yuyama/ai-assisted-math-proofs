import WNGeometryTreeVertexExcursions
import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalForest

/-! A hyperbolic marked group acting on a tree without inversions
has quasiconvex vertex stabilizers when its edge stabilizers are
quasiconvex. Only the finite generator-path edge pool is needed
to make the quasiconvexity bound uniform at a vertex. -/
namespace WNPlane.TreeAction

open SimpleGraph MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.TreeSplitting WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
noncomputable section
variable {G T V : Type} [Group G] {ev : T→G} {D : Rooted V}
variable (A : Action G V D)

private theorem endpoints_of_tree_edge (e : Sym2 V) (he : e∈(graph D).edgeSet) :
    ∃ u v, D.Adj u v ∧ s(u,v)=e := by
  induction e using Sym2.inductionOn with
  | hf u v => exact ⟨u,v,he,rfl⟩

/-- The vertex stabilizer is quasiconvex even when the original
tree is not locally finite. -/
theorem vertex_stabilizer_quasiconvex_of_tree_edges (m : Marking ev) (C : ℕ)
    (hyper : Rips.FourPoint (wordDistance m) C) (o : V) (no : NoInversion A)
    (qc : ∀ u v, D.Adj u v →
      ∃ R, SetConvex (wordDistance m) (↑(WNPlane.FreeFactors.Fix A u ⊓ WNPlane.FreeFactors.Fix A v) : Set G) R) :
    ∃ R, SetConvex (wordDistance m) (WNPlane.FreeFactors.Fix A o : Set G) R := by
  classical
  let _ := unorderedTreeEdgeAction A
  let _ := WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexMulAction A
  let M := wordDistance m
  let H := WNPlane.FreeFactors.Fix A o
  obtain ⟨pool,edges,source⟩ := tree_cut_source_pool A m o
  have reps (e : pool) : ∃ u v, D.Adj u v ∧ s(u,v)=e.val :=
    endpoints_of_tree_edge e.val (edges e.property)
  choose u v description using reps
  let J (e : pool) := WNPlane.FreeFactors.Fix A (u e) ⊓ WNPlane.FreeFactors.Fix A (v e)
  choose Q proof using fun e : pool => qc (u e) (v e) (description e).1
  let maxQ := (Finset.univ : Finset pool).sup Q
  have qcPool (f : pool) : SetConvex M (J f : Set G) maxQ := by
    intro a ha hb j hj
    obtain ⟨z,hz,ds⟩ := proof f a ha hb j hj
    exact ⟨z,hz,ds.trans (Finset.le_sup (f := Q) (Finset.mem_univ f))⟩
  let vert := insert o ((Finset.univ : Finset pool).image u ∪ (Finset.univ : Finset pool).image v)
  obtain ⟨L,near⟩ := bounded_transporter_difference (U := V) m vert
  obtain ⟨R,pair⟩ := bounded_tree_cut_crossing_cosets A m o no
  refine ⟨3*R+C+maxQ+L,?_⟩
  intro arc start last i hi
  by_cases move : A.act (arc.v i) o=o
  · exact ⟨arc.v i,move,by rw [M.refl]; omega⟩
  obtain ⟨w,l,r,s,t,wo,l_le,le_r,r_end,changeL,changeR⟩ :=
    two_crossings_around_moved_vertex A m o arc start last i hi move
  let g := arc.v l
  let h := arc.v r
  obtain ⟨z,hz,moveEdge⟩ := source o w g s changeL
  let f : pool := ⟨z,hz⟩
  have oriented : (A.act g (u f)=o ∧ A.act g (v f)=w) ∨
      (A.act g (u f)=w ∧ A.act g (v f)=o) := by
    have physical : s(u f,v f)=z := (description f).2
    rw [←physical] at moveEdge
    exact Sym2.eq_iff.mp moveEdge
  have nearH : ∃ h₀∈H, M.d g h₀≤L := by
    have origin (a : V) (ha : a∈vert) (ta : g•a=o) : ∃ p∈H, M.d g p≤L := by
      obtain ⟨p,hp,close⟩ := near o a (Finset.mem_insert_self ..) ha o 1 g (one_smul ..) ta
      exact ⟨p,MulAction.mem_stabilizer_iff.mp hp,by simpa only [mul_one] using close⟩
    rcases oriented with ⟨eu,_⟩|⟨_,ev₀⟩
    · exact origin (u f) (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem u (Finset.mem_univ f)))) eu
    · exact origin (v f) (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem v (Finset.mem_univ f)))) ev₀
  let K := WNPlane.FreeFactors.Fix A o ⊓ WNPlane.FreeFactors.Fix A w
  have conjugation (k : G) (hk : k∈K) : g⁻¹*k*g∈J f := by
    have kfix : k•s(o,w)=s(o,w) := MulAction.mem_stabilizer_iff.mp
      ((unordered_edge_stabilizer A no wo).symm ▸ hk)
    have fix : (g⁻¹*k*g)•z=z := by
      rw [mul_smul,mul_smul,moveEdge,kfix,←moveEdge,inv_smul_smul]
    have e := (unordered_edge_stabilizer A no (description f).1)
    apply e ▸ MulAction.mem_stabilizer_iff.mpr ?_
    rwa [(description f).2]
  have source_to_cut (x : G) (hx : x∈J f) : g*x*g⁻¹∈K := by
    have hfix : x•s(u f,v f)=s(u f,v f) := MulAction.mem_stabilizer_iff.mp
      ((unordered_edge_stabilizer A no (description f).1).symm ▸ hx)
    apply (unordered_edge_stabilizer A no wo) ▸ MulAction.mem_stabilizer_iff.mpr ?_
    have sourceRead : s(u f,v f)=z := (description f).2
    rw [←moveEdge,mul_smul,mul_smul,inv_smul_smul,←sourceRead,hfix]
  let S := (g*·) '' (J f : Set G)
  have qS : SetConvex M S maxQ := translate m (J f : Set G) maxQ (qcPool f) g
  obtain ⟨k,hk,right⟩ := pair o w wo g h s t changeL changeR
  have firstNear : ∃ x∈S, M.d g x≤R := by
    exact ⟨g,⟨1,(J f).one_mem,mul_one g⟩,by rw [M.refl]; omega⟩
  have secondNear : ∃ x∈S, M.d h x≤R :=
    ⟨k*g,⟨g⁻¹*k*g,conjugation k hk,by group⟩,right⟩
  let part := (arc.pre r (by omega)).post l (by change l≤r; omega)
  have statementFirst : part.first=g := by simp [part,g,Arc.pre]
  have statementLast : part.last=h := (Arc.post_last (arc.pre r (by omega)) l (by change l≤r; omega)).trans rfl
  have iPart : i-l≤part.n := by change i-l≤r-l; omega
  obtain ⟨p,hp,nearP⟩ := thick_arc m C hyper S maxQ qS R part
    (statementFirst ▸ firstNear) (statementLast ▸ secondNear) (i-l) iPart
  have atI : part.v (i-l)=arc.v i := by
    change arc.v (l+(i-l))=arc.v i
    rw [Nat.add_sub_of_le l_le]
  rw [atI] at nearP
  obtain ⟨a,ha,read⟩ := hp
  obtain ⟨z,hz,dz⟩ := nearH
  let q := g*a*g⁻¹
  have qH : q∈H := (source_to_cut a ha).1
  have closer := MullerSchupp.CenterGeometry.dist_translate m.norm q g z
  change M.d (q*g) (q*z)=M.d g z at closer
  rw [show q*g=p by dsimp [q]; rw [←read]; group] at closer
  have finish : M.d p (q*z)≤L := closer.trans_le dz
  exact ⟨q*z,H.mul_mem qH hz,(M.triangle (arc.v i) p (q*z)).trans (Nat.add_le_add nearP finish)⟩

end
end WNPlane.TreeAction

#print axioms WNPlane.TreeAction.vertex_stabilizer_quasiconvex_of_tree_edges
