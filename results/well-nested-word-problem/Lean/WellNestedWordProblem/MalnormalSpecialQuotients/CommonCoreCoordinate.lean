import WellNestedWordProblem.MalnormalSpecialQuotients.VertexQuotientSheets
import WellNestedWordProblem.MalnormalSpecialQuotients.WallContactFiberSeparation

/-! Once the vertex kernels can be synchronized, each family
of finite local observations admits a common regular coordinate. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

noncomputable section
variable {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V}

def CofinalCompatibleVertexKernels (a b : V) : Prop :=
  ∀ P : ∀ i : Orbit G V,FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out),
    ∃ K : ∀ i : Orbit G V,FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out),
      (∀ i,(K i).toSubgroup≤(P i).toSubgroup) ∧
      ∀ g : edgeGroup G a b,
        vertexCocycle G g.val a∈(K (vertexClass G a)).toSubgroup ↔
        vertexCocycle G g.val b∈(K (vertexClass G b)).toSubgroup

theorem common_normal_vertex_refinement
    (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y,X.Adj x y→Cross G a b x y)
    (sync : CofinalCompatibleVertexKernels (G:=G) a b)
    (P : ∀ i : Orbit G V,FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out)) :
    ∃ N : FiniteIndexNormalSubgroup G,∀ i,
      N.toSubgroup.comap (MulAction.stabilizer G i.out).subtype≤(P i).toSubgroup := by
  obtain ⟨K,small,compatible⟩ := sync P
  obtain ⟨N,read⟩ := finite_normal_exact_vertex_kernels tree moves safe edge one K compatible
  refine ⟨N,?_⟩
  intro i h mem
  have fixes : h.val • i.out=i.out := h.property
  let t := vertexTransport G i.out
  have eq : vertexClass G i.out=i := Quotient.out_eq i
  have atRep : t • i.out=i.out := by
    have hit := vertex_transport_smul G i.out
    rwa [eq] at hit
  let s : MulAction.stabilizer G i.out := ⟨t,atRep⟩
  have cocycle := (read h.val i.out fixes).mp mem
  have value : (vertexCocycle G h.val i.out).val=t⁻¹*h.val*t := vertex_cocycle_of_fixed fixes
  have conjugate :
      ∃ hi : MulAction.stabilizer G i.out,hi∈(K i).toSubgroup ∧ s*hi*s⁻¹=h := by
    have cast (j : Orbit G V) (hj : j=i) (k : MulAction.stabilizer G j.out)
        (hk : k∈(K j).toSubgroup) : ∃ z : MulAction.stabilizer G i.out,z∈(K i).toSubgroup ∧ z.val=k.val := by
      subst j
      exact ⟨k,hk,rfl⟩
    obtain ⟨z,hz,readZ⟩ := cast (vertexClass G i.out) eq (vertexCocycle G h.val i.out) cocycle
    refine ⟨z,hz,Subtype.ext ?_⟩
    change t*z.val*t⁻¹=h.val
    rw [readZ,value]
    group
  obtain ⟨z,inside,rfl⟩ := conjugate
  exact small i ((K i).isNormal'.conj_mem z inside s)

theorem common_coordinate_for_finite_vertex_actions
    (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y,X.Adj x y→Cross G a b x y)
    (sync : CofinalCompatibleVertexKernels (G:=G) a b)
    (W : Orbit G V→Type) [∀ i,Finite (W i)]
    [∀ i,MulAction (MulAction.stabilizer G i.out) (W i)] :
    ∃ N : FiniteIndexNormalSubgroup G,∀ i (h : MulAction.stabilizer G i.out),
      (QuotientGroup.mk' N.toSubgroup) h.val=1 → ∀ x : W i,h • x=x := by
  let act (i : Orbit G V) := MulAction.toPermHom (MulAction.stabilizer G i.out) (W i)
  let P (i : Orbit G V) := FiniteIndexNormalSubgroup.ofSubgroup (act i).ker
  obtain ⟨N,test⟩ := common_normal_vertex_refinement tree moves safe edge one sync P
  refine ⟨N,?_⟩
  intro i h read x
  have value : act i h=1 := test i ((QuotientGroup.eq_one_iff h.val).mp read)
  exact congrArg (fun p : Equiv.Perm (W i)=>p x) value

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.common_coordinate_for_finite_vertex_actions
