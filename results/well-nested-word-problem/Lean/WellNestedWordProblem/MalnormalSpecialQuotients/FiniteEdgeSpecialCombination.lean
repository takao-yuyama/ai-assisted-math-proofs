import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteEdgeTorsionCover
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteModelMalnormality
import WellNestedWordProblem.MalnormalSpecialQuotients.SpecialWedgeLoops
import WellNestedWordProblem.RelativeSurfaceMaps.FiniteCoverTree
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentEdges

/-! In the finite-edge case the vertex covers can be chosen
special. Their restrictions to the finite edge groups are
trivial, and the resulting cover decomposes as a finite free
product of special groups. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
open WNPlane.TreeAction (Preserves)
attribute [local instance] WNPlane.projectInstance
set_option maxHeartbeats 4500000
noncomputable section

variable {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V}

private def fixedVertexCoordinate (v : V) :
    MulAction.stabilizer G v ≃* MulAction.stabilizer G (vertexClass G v).out := by
  let h := vertexTransport G v
  let q := (vertexClass G v).out
  have here : h • q=v := vertex_transport_smul G v
  exact
    { toFun := fun g=>⟨h⁻¹*g.val*h,by
        change (h⁻¹*g.val*h) • q=q
        rw [mul_smul,mul_smul,here,show g.val • v=v from g.property,←here,inv_smul_smul]⟩
      invFun := fun g=>⟨h*g.val*h⁻¹,by
        change (h*g.val*h⁻¹) • v=v
        have back : h⁻¹ • v=q := by rw [←here,inv_smul_smul]
        rw [mul_smul,mul_smul,back,show g.val • q=q from g.property,here]⟩
      left_inv := fun x=>Subtype.ext (by change h*(h⁻¹*x.val*h)*h⁻¹=x.val;group)
      right_inv := fun x=>Subtype.ext (by change h⁻¹*(h*x.val*h⁻¹)*h=x.val;group)
      map_mul' := fun g k=>Subtype.ext (by
        change h⁻¹*(g.val*k.val)*h=(h⁻¹*g.val*h)*(h⁻¹*k.val*h)
        group) }

private theorem fixed_vertex_coordinate_reads (v : V) (g : G) (fix : g • v=v) :
    fixedVertexCoordinate v ⟨g,fix⟩=vertexCocycle G g v :=
  Subtype.ext (vertex_cocycle_of_fixed fix).symm

theorem special_vertex_kernels_for_finite_edge (tree : X.IsTree)
    (moves : Preserves G X) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y,X.Adj x y→Cross G a b x y)
    (models : ∀ v : V,VirtualFiniteSpecialModel (MulAction.stabilizer G v)) [Finite (edgeGroup G a b)] :
    ∃ N : FiniteIndexNormalSubgroup G,(∀ (g : G), g ∈ N.toSubgroup → IsOfFinOrder g → g = 1) ∧
      (letI := MulAction.compHom V N.toSubgroup.subtype
       ∀ v : V, FiniteSpecialModel (MulAction.stabilizer N.toSubgroup v)) := by
  choose K hK using fun i : TreeFilling.Orbit G V=>(models i.out).normal_model
  have torsionFree (i : TreeFilling.Orbit G V) (g : MulAction.stabilizer G i.out)
      (inside : g∈K i) (tor : IsOfFinOrder g) : g=1 := by
    obtain ⟨m,pos,eq⟩ := tor.exists_pow_eq_one
    let k : (K i).toSubgroup := ⟨g,inside⟩
    have tk : IsOfFinOrder k := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,pos,Subtype.ext eq⟩
    exact congrArg Subtype.val (finite_special_torsionfree (hK i) k tk)
  have edgeKernel (g : edgeGroup G a b) (v : V) (fix : g.val • v=v) :
      vertexCocycle G g.val v∈K (vertexClass G v) ↔ g.val=1 := by
    let z : MulAction.stabilizer G v := ⟨g.val,fix⟩
    obtain ⟨n,pos,power⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
    have tor : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext
      (congrArg (fun a : edgeGroup G a b=>a.val) power)⟩
    rw [←fixed_vertex_coordinate_reads v g.val fix]
    constructor
    · intro stays
      let e := fixedVertexCoordinate (G:=G) v
      have tor' : IsOfFinOrder (e z) := e.toMonoidHom.isOfFinOrder tor
      have eq := torsionFree (vertexClass G v) (e z) stays tor'
      exact congrArg Subtype.val (e.injective (eq.trans (map_one e).symm))
    · intro one
      have zOne : (⟨g.val,fix⟩ : MulAction.stabilizer G v)=1 := Subtype.ext one
      rw [zOne,map_one]
      exact (K (vertexClass G v)).toSubgroup.one_mem
  obtain ⟨N,nt,exactK⟩ := torsionfree_cover_of_compatible_vertex_kernels tree moves safe edge one K
    torsionFree (fun g=>(edgeKernel g a g.property.1).trans (edgeKernel g b g.property.2).symm)
  refine ⟨N,nt,?_⟩
  let _ := MulAction.compHom V N.toSubgroup.subtype
  intro v
  let A := MulAction.stabilizer N.toSubgroup v
  let B := (K (vertexClass G v)).toSubgroup
  let e := fixedVertexCoordinate (G:=G) v
  have read (g : MulAction.stabilizer G v) : g.val∈N ↔ e g∈B := by
    rw [fixed_vertex_coordinate_reads v g.val g.property]
    exact exactK g.val v g.property
  let u : A≃*B :=
    { toFun := fun g=>⟨e ⟨g.val.val,g.property⟩,(read _).mp g.val.property⟩
      invFun := fun k=>⟨⟨(e.symm k.val).val,(read _).mpr (by rw [e.apply_symm_apply];exact k.property)⟩,
        (e.symm k.val).property⟩
      left_inv := fun g=>Subtype.ext (Subtype.ext (by
        change (e.symm (e ⟨g.val.val,g.property⟩)).val=g.val.val
        rw [e.symm_apply_apply]))
      right_inv := fun k=>Subtype.ext (e.apply_symm_apply k.val)
      map_mul' := fun x y=>Subtype.ext (map_mul e ⟨x.val.val,x.property⟩ ⟨y.val.val,y.property⟩) }
  obtain ⟨L,W,finiteL,finiteW,E,symm,ir,Y,w,⟨j⟩⟩ := hK (vertexClass G v)
  exact ⟨L,W,finiteL,finiteW,E,symm,ir,Y,w,⟨u.trans j⟩⟩

private theorem integer_special_model : FiniteSpecialModel (Multiplicative ℤ) := by
  let e := FreeGroup.mulEquivIntOfUnique (α := Unit)
  let _ : IsFreeGroup (Multiplicative ℤ) := IsFreeGroup.ofMulEquiv e
  let _ : Group.FG (Multiplicative ℤ) := Group.fg_of_surjective (f:=e.toMonoidHom) e.surjective
  exact free_model

theorem finite_edge_one_orbit_combination (tree : X.IsTree)
    (moves : Preserves G X) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y,X.Adj x y→Cross G a b x y)
    (models : ∀ v : V,VirtualFiniteSpecialModel (MulAction.stabilizer G v)) [Finite (edgeGroup G a b)] :
    VirtualFiniteSpecialModel G := by
  classical
  obtain ⟨N,torsionFree,smallModels⟩ := special_vertex_kernels_for_finite_edge tree moves safe edge one models
  let M := N.toSubgroup
  let _ : M.FiniteIndex := N.isFiniteIndex'
  let T := WNPlane.TreeAction.rooted tree a
  let A := WNPlane.TreeAction.action tree a moves
  let B := coverAction A M
  have noInversion : NoInversion B := by
    intro g x y adj h
    exact safe g.val ((WNPlane.TreeAction.adjacency tree a _ _).mp adj) h
  have allFinite (x y : V) (adj : X.Adj x y) : Finite (edgeGroup G x y) := by
    obtain ⟨g,⟨left,right⟩|⟨left,right⟩⟩ := one x y adj
    · have pulls (h : edgeGroup G x y) : g⁻¹*h.val*g∈edgeGroup G a b := by
        constructor
        · change (g⁻¹*h.val*g) • a=a
          rw [mul_smul,mul_smul,left,show h.val • x=x from h.property.1,←left,inv_smul_smul]
        · change (g⁻¹*h.val*g) • b=b
          rw [mul_smul,mul_smul,right,show h.val • y=y from h.property.2,←right,inv_smul_smul]
      exact Finite.of_injective (fun h=> (⟨_,pulls h⟩ : edgeGroup G a b))
        (fun i j h=>Subtype.ext (by
          have eq := congrArg (fun w : edgeGroup G a b => w.val) h
          change g⁻¹*i.val*g=g⁻¹*j.val*g at eq
          exact mul_left_cancel (mul_right_cancel eq)))
    · have pulls (h : edgeGroup G x y) : g⁻¹*h.val*g∈edgeGroup G a b := by
        constructor
        · change (g⁻¹*h.val*g) • a=a
          rw [mul_smul,mul_smul,left,show h.val • y=y from h.property.2,←left,inv_smul_smul]
        · change (g⁻¹*h.val*g) • b=b
          rw [mul_smul,mul_smul,right,show h.val • x=x from h.property.1,←right,inv_smul_smul]
      exact Finite.of_injective (fun h=> (⟨_,pulls h⟩ : edgeGroup G a b))
        (fun i j h=>Subtype.ext (by
          have eq := congrArg (fun w : edgeGroup G a b => w.val) h
          change g⁻¹*i.val*g=g⁻¹*j.val*g at eq
          exact mul_left_cancel (mul_right_cancel eq)))
  have free : EdgeFree B := by
    intro g e eq
    have adj := (WNPlane.TreeAction.adjacency tree a _ _).mp e.edge
    let _ := allFinite e.src e.dst adj
    let k : edgeGroup G e.src e.dst :=
      ⟨g.val,congrArg Edge.src eq,congrArg Edge.dst eq⟩
    exact Subtype.ext (torsionFree _ g.property ((edgeGroup G e.src e.dst).subtype.isOfFinOrder (isOfFinOrder_of_finite k)))
  let _ : Finite (TreeFilling.Orbit G V) := vertex_orbits_finite_of_one_edge_orbit tree edge one
  let _ : Finite (MullerSchupp.GroupTree.Orbit A) :=
    Finite.of_equiv (TreeFilling.Orbit G V) (WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexClasses A)
  let _ : Finite (MullerSchupp.GroupTree.Orbit B) := cover_finite_vertex_orbits A M
  let e : Edge T := ⟨a,b,(WNPlane.TreeAction.adjacency tree a a b).mpr edge⟩
  let _ : Finite (EdgeClass A) := by
    refine Finite.of_surjective (fun _ : Unit=>orbitEdge A e) ?_
    intro q
    obtain ⟨z,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨g,⟨left,right⟩|⟨left,right⟩⟩ := one z.src z.dst ((WNPlane.TreeAction.adjacency tree a _ _).mp z.edge)
    · exact ⟨(),Quotient.sound ⟨g,.inl (Edge.ext left right)⟩⟩
    · exact ⟨(),Quotient.sound ⟨g,.inr (Edge.ext right left)⟩⟩
  let _ : Finite (EdgeClass B) := finite_edge_classes
    (cover_finite_edge_orbits A M (finite_edge_orbits_of_classes A))
  let d := connectedDomain B
  have chunks (i : Index d) : FiniteSpecialModel (Factor d i) := by
    cases i with
    | inl v => exact smallModels (d.point v)
    | inr k => exact integer_special_model
  obtain ⟨L,W,finiteL,finiteW,E,symm,ir,Y,w,⟨j⟩⟩ := finite_special_model_of_free_product chunks
  exact ⟨M,inferInstance,L,W,finiteL,finiteW,E,symm,ir,Y,w,⟨(decomposition d noInversion free).symm.trans j⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_edge_one_orbit_combination
