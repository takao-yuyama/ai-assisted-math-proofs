import WNPlaneRootedTreeAction
import WNPlaneCyclic

/-! Removing inversions requires at most two cosets. The color at one
vertex determines a proper two-coloring of a connected graph, hence the
subgroup preserving the colors has finite index and still has finitely
many vertex orbits. -/
namespace WNPlane.TreeAction
open SimpleGraph
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] [MulAction G V] {X:SimpleGraph V}

theorem extend_color (conn:X.Connected) {o:V} {f g:V→Fin 2}
    (vf:∀{v w},X.Adj v w→f v≠f w) (vg:∀{v w},X.Adj v w→ g v≠g w)
    (same:f o=g o) : f=g := by
  have two : ∀a b c:Fin 2,a≠b→a≠c→b=c := by decide
  have travel {x y:V} (p:X.Walk x y) : f x=g x→f y=g y := by
    induction p with
    | nil => exact id
    | cons edge rest ih =>
      intro e; apply ih; exact two _ _ _ (vf edge) (e ▸ vg edge)
  apply funext; intro v
  obtain ⟨p⟩ := conn o v
  exact travel p same

def colorKer (c:V→Fin 2) : Subgroup G where
  carrier := {g | ∀x:V,c (g•x)=c x}
  one_mem' := by simp
  mul_mem' {g h} hg hh x := by rw [mul_smul,hg,hh]
  inv_mem' {g} hg x := by simpa only [smul_inv_smul] using (hg (g⁻¹•x)).symm

theorem color_index (tree:X.IsTree) (pres:Preserves G X) (o:V) (c:X.Coloring (Fin 2)) :
    (colorKer (G:=G) c).FiniteIndex := by
  classical
  let H := colorKer (G:=G) c
  let f (q:G⧸H) := c (q.out⁻¹•o)
  have inj : Function.Injective f := by
    intro p q same
    have equal := extend_color tree.connected (o:=o) (f:=fun v=>c (p.out⁻¹•v)) (g:=fun v=>c (q.out⁻¹•v))
      (fun h => c.valid (pres _ h)) (fun h => c.valid (pres _ h)) same
    have az : p.out⁻¹*q.out∈H := by
      intro x
      simpa only [mul_smul,inv_smul_smul] using congrFun equal (q.out•x)
    have quot : (p.out:G⧸H)=(q.out:G⧸H) := QuotientGroup.eq.mpr az
    simpa only [Quotient.out_eq] using quot
  let _ := Finite.of_injective f inj
  exact Subgroup.finiteIndex_of_finite_quotient

theorem finite_index_orbits (H:Subgroup G) [H.FiniteIndex] (vs:List V)
    (original:∀x,∃v∈vs,∃g:G,g•v=x) : ∃W:List V,∀x,∃w∈W,∃h:H,h•w=x := by
  classical
  let _ := Fintype.ofFinite (G⧸H)
  let cs := (Finset.univ:Finset (G⧸H)).toList
  let W := cs.flatMap fun q => vs.map (fun v=>q.out⁻¹•v)
  refine ⟨W,fun x => ?_⟩
  obtain ⟨v,hv,g,rfl⟩ := original x
  let q : G⧸H := ((g⁻¹:G):G⧸H)
  have cq : (q.out:G⧸H)=((g⁻¹:G):G⧸H) := Quotient.out_eq q
  have h := H.inv_mem (QuotientGroup.eq.mp cq)
  have hg : g*q.out∈H := by simpa using h
  exact ⟨q.out⁻¹•v,List.mem_flatMap.mpr ⟨q,by simp [cs],List.mem_map.mpr ⟨v,hv,rfl⟩⟩,
    ⟨g*q.out,hg⟩,by change (g*q.out)•(q.out⁻¹•v)=g•v; rw [mul_smul,smul_inv_smul]⟩

theorem virtually_free_of_action (tree:X.IsTree) (pres:Preserves G X)
    (verts:∃v:List V,∀x,∃y∈v,∃g:G,g•y=x) (stab:∀v:V,{g:G | g•v=v}.Finite) :
    ∃H:Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  classical
  let o := tree.connected.nonempty.some
  let c := tree.coloringTwoOfVert o
  let H := colorKer (G:=G) c
  let _ : H.FiniteIndex := color_index tree pres o c
  obtain ⟨vs,reach⟩ := verts
  have run : Preserves H X := fun g _ _ e => pres g.val e
  have noswap (g:H) (v w:V) (edge:X.Adj v w) (move:g•v=w) : g•w≠v := by
    exfalso
    exact c.valid edge (move ▸ (g.property v).symm)
  have st (v:V) : {g:H | g•v=v}.Finite := (stab v).preimage H.subtype_injective.injOn
  have h := no_inversions tree o run noswap (finite_index_orbits H vs reach) st
  exact (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp (WNPlane.finite_index_extension H ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup H).mpr h))

#print axioms virtually_free_of_action
end WNPlane.TreeAction
