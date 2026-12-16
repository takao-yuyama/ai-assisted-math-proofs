import WellNestedWordProblem.MalnormalSpecialQuotients.VisibleCorePaths
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexCoreObservationTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.RegularizedCoreSheets

/-! Assemble a finite separating action from the finite local
coset observations of an actual subgroup core. The common regular
quotient makes the sheet actions at both ends of the edge regular. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
noncomputable section

variable {G V Q : Type} [Group G] [MulAction G V] [Group Q] [Finite Q] {X : SimpleGraph V}
variable (H : Subgroup G) (U : Set V)
variable (q : G→*Q)

@[instance_reducible] def coreRegularCoordinateAction : MulAction G Q where
  smul g r := q g*r
  one_smul r := by change q 1*r=r; rw [map_one,one_mul]
  mul_smul g h r := by change q (g*h)*r=q g*(q h*r); rw [map_mul,mul_assoc]

variable {W : Orbit G V → Type} [∀ i,MulAction (MulAction.stabilizer G i.out) (W i)]
variable [∀ i,Finite (W i)] [∀ i,Nonempty (W i)]
variable (raw : ∀ i : Orbit G V,(G⧸H)→W i)

def localCoreObservation (v : V) (z : G⧸H) : W (vertexClass G v) :=
  raw (vertexClass G v) ((vertexTransport G v)⁻¹ • z)

theorem separate_subgroup_from_finite_local_core_observations
    (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ v w,X.Adj v w → Cross G a b v w)
    (stable : ∀ (h : H) x,h.val • x∈U↔x∈U)
    (connected : (X.induce U).Preconnected) (inA : a∈U)
    (kernel : ∀ i (g : MulAction.stabilizer G i.out),q g.val=1 → ∀ x : W i,g • x=x)
    (reads : ∀ i (h : MulAction.stabilizer G i.out) (z : G⧸H),
      coreCosetVisible H U i.out z → raw i (h.val • z)=h • raw i z)
    (reflect : ∀ (z z' : G⧸H),
      coreCosetVisible H U a z → coreCosetVisible H U b z →
      coreCosetVisible H U a z' → coreCosetVisible H U b z' →
      (localCoreObservation H raw b z=localCoreObservation H raw b z' ↔
        localCoreObservation H raw a z=localCoreObservation H raw a z'))
    (g : G) (there : g⁻¹ • a∈U)
    (different : localCoreObservation H raw a (QuotientGroup.mk g)≠
      localCoreObservation H raw a (QuotientGroup.mk 1)) :
    ∃ N : FiniteIndexNormalSubgroup G,SeparateIn N (H : Set G) g := by
  classical
  let _ : Finite (Orbit G V) := vertex_orbits_finite_of_one_edge_orbit tree edge one
  let _ : Fintype (Orbit G V) := Fintype.ofFinite _
  let qi (i : Orbit G V) := q.comp (MulAction.stabilizer G i.out).subtype
  obtain ⟨n,positive,acts,pack,read,free⟩ := regularize_finite_orbit_observations qi kernel
  let _ : MulAction G Q := coreRegularCoordinateAction q
  let Z := (G⧸H)×Q
  let obs0 (i : Orbit G V) (z : Z) : Fin n := pack i (raw i z.1,z.2)
  let obs := vertexCoreObservation obs0
  let act := vertexSheetAction acts
  let vis (v : V) (z : Z) := coreCosetVisible H U v z.1
  have invariant (t : G) (v : V) (z : Z) : vis (t • v) (t • z)↔vis v z :=
    core_coset_visibility_equivariant H U stable t v z.1
  have atRep (i : Orbit G V) (h : MulAction.stabilizer G i.out) (z : Z) (atZ : vis i.out z) :
      obs0 i (h.val • z)=acts i h (obs0 i z) := by
    change pack i (raw i (h.val • z.1),q h.val*z.2)=acts i h (pack i (raw i z.1,z.2))
    rw [reads i h z.1 atZ,read]
    rfl
  have nat (t : G) (v : V) (z : Z) (atZ : vis v z) :
      obs (t • v) (t • z)=act t v (obs v z) :=
    vertex_core_observation_moves obs0 acts vis invariant atRep t v z atZ
  have recover (v : V) (z z' : Z) : obs v z=obs v z' ↔
      localCoreObservation H raw v z.1=localCoreObservation H raw v z'.1 ∧ z.2=z'.2 := by
    change pack (vertexClass G v)
      (localCoreObservation H raw v z.1,q (vertexTransport G v)⁻¹*z.2)=
      pack (vertexClass G v) (localCoreObservation H raw v z'.1,q (vertexTransport G v)⁻¹*z'.2) ↔ _
    rw [(pack _).injective.eq_iff,Prod.mk.injEq,mul_right_inj]
  have reflect' (z z' : Z) (az : vis a z) (bz : vis b z)
      (az' : vis a z') (bz' : vis b z') : obs b z=obs b z'↔obs a z=obs a z' := by
    rw [recover,recover,reflect z.1 z'.1 az bz az' bz']
  have onFixed (t : G) (v : V) (fix : t • v=v) (s : Fin n) : act t v s=s↔q t=1 := by
    have interpreted := free (vertexClass G v) (vertexCocycle G t v) s
    change act t v s=s↔q (vertexCocycle G t v).val=1 at interpreted
    rw [interpreted,vertex_cocycle_of_fixed fix,map_mul,map_mul,map_inv]
    constructor
    · intro z
      have move := congrArg (fun u=>q (vertexTransport G v)*u*(q (vertexTransport G v))⁻¹) z
      simp only [←mul_assoc,mul_inv_cancel,one_mul,mul_one,inv_mul_cancel] at move
      rwa [mul_assoc (q t),mul_inv_cancel,mul_one] at move
    · intro z
      rw [z,mul_one,inv_mul_cancel]
  have kernelRead (t : G) (v : V) (fix : t • v=v) : act t v=1↔q t=1 := by
    constructor
    · intro h
      let x : Fin n := ⟨0,positive⟩
      exact (onFixed t v fix x).mp (congrArg (fun a : Equiv.Perm (Fin n)=>a x) h)
    · intro h
      exact Equiv.ext fun x=>(onFixed t v fix x).mpr h
  exact separate_subgroup_from_visible_core_sheets H U stable moves tree safe edge one act
    (vertex_sheet_action_one acts) (vertex_sheet_action_mul acts)
    (fun t=>(kernelRead t.val a t.property.1).trans (kernelRead t.val b t.property.2).symm)
    (fun t x seen=>(kernelRead t.val a t.property.1).mpr ((onFixed t.val a t.property.1 x).mp seen))
    (fun t x seen=>(kernelRead t.val b t.property.2).mpr ((onFixed t.val b t.property.2 x).mp seen))
    obs nat reflect' connected inA g there (1 : Q) (fun h _ seen=>different ((recover a _ _).mp seen).1)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.separate_subgroup_from_finite_local_core_observations
