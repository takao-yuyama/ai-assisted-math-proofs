import WellNestedWordProblem.CubicalGeometry.ActualOrbitActions
import InvariantGraphColoring.InvariantMeasure
import WellNestedWordProblem.CubicalGeometry.LinkFiniteBalls

/-! Once a wall filling has made stabilizer images finite and kept
neighboring walls distinct, the proximity graph of the actual kernel
orbits admits an invariant proper colouring law. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (vertex Orbit quotientGraph)
open MeasureTheory
variable {G Q W:Type} [Group G] [Group Q] [MulAction G W] [Countable W]
variable (E:SimpleGraph W) (R:Finset W) (F:Finset (W×W))

theorem orbit_coloring (π:G→*Q) (sur:Function.Surjective π)
    (pres:∀g:G,∀{x y},E.Adj x y→E.Adj (g•x) (g•y))
    (vertices:∀x:W,∃g:G,g•x∈R) (edges:∀x y,E.Adj x y→∃g:G,(g•x,g•y)∈F)
    (finite_:∀x∈R,Finite ((MulAction.stabilizer G x).map π))
    (separate:∀x y,E.Adj x y→vertex π.ker x≠vertex π.ker y):
    letI:=OrbitActions.induced (X:=W) π sur
    ∃k:ℕ,∃μ:ProbabilityMeasure (Orbit π.ker W→Fin (k+1)),
      (∀q:Q,μ.map (InvariantGraphColoring.permute (MulAction.toPerm q))=μ) ∧
      ∀ᵐ c ∂μ.toMeasure,∀x y,E.Adj x y → c (vertex π.ker x)≠c (vertex π.ker y):=by
  classical
  letI : DecidableEq (Orbit π.ker W):=Classical.decEq _
  letI:=OrbitActions.induced (X:=W) π sur
  let Y:=quotientGraph π.ker E
  have moves (q:Q) {u v} (a:Y.Adj u v):Y.Adj (q•u) (q•v):=by
    obtain ⟨g,rfl⟩:=sur q
    obtain ⟨_,x,y,xy,rfl,rfl⟩:=(SimpleGraph.map_adj' ..).mp a
    rw [OrbitActions.move π sur,OrbitActions.move π sur]
    exact (SimpleGraph.map_adj' ..).mpr ⟨separate _ _ (pres g xy),_,_,pres g xy,rfl,rfl⟩
  have stabilizers (u:Orbit π.ker W):Finite (MulAction.stabilizer Q u):=by
    induction u using Quotient.inductionOn with
    | h x=>
      obtain ⟨g,hg⟩:=vertices x
      let _ : Finite (MulAction.stabilizer Q (vertex π.ker (g•x))):=by
        rw [OrbitActions.stabilizer π sur]; exact finite_ _ hg
      let e:=(MulAction.stabilizerEquivStabilizer (OrbitActions.move π sur g x).symm)
      exact Finite.of_injective e e.injective
  let pair (p:W×W):=(vertex π.ker p.1,vertex π.ker p.2)
  have cover (u v) (uv:Y.Adj u v):∃q:Q,(q•u,q•v)∈F.image pair:=by
    obtain ⟨_,x,y,edge,rfl,rfl⟩:=(SimpleGraph.map_adj' ..).mp uv
    obtain ⟨g,hit⟩:=edges x y edge
    exact ⟨π g,Finset.mem_image.mpr ⟨_,hit,Prod.ext (OrbitActions.move π sur g x).symm (OrbitActions.move π sur g y).symm⟩⟩
  let N (u:Orbit π.ker W):=(LinkOrbit.finite_neighbors Y (F.image pair) cover u (stabilizers u)).toFinset
  have mem (u v):v∈N u ↔ Y.Adj u v:=Set.Finite.mem_toFinset _
  have equiv (q:Q) (u:Orbit π.ker W):(N u).image (MulAction.toPerm q)=N (q•u):=by
    ext v
    constructor
    · rintro h
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
      exact (mem ..).mpr (moves q ((mem ..).mp hw))
    · intro h
      have back:=moves q⁻¹ ((mem ..).mp h)
      exact Finset.mem_image.mpr ⟨q⁻¹•v,(mem ..).mpr (by simpa using back),smul_inv_smul q v⟩
  let k:=R.sup (fun x=>(N (vertex π.ker x)).card)
  have bound (u:Orbit π.ker W):(N u).card≤k:=by
    induction u using Quotient.inductionOn with
    | h x=>
      obtain ⟨g,hit⟩:=vertices x
      have eq:=congrArg Finset.card (equiv (π g) (vertex π.ker x))
      rw [Finset.card_image_of_injective _ (MulAction.toPerm (π g)).injective,OrbitActions.move π sur] at eq
      exact eq ▸ Finset.le_sup (f:=fun x=>(N (vertex π.ker x)).card) hit
  obtain ⟨μ,inv,proper⟩:=InvariantGraphColoring.exists_invariant_proper_coloring_measure N k bound
    (fun u v h=>(mem ..).mpr ((mem ..).mp h).symm) (fun u h=>((mem ..).mp h).ne rfl)
  refine ⟨k,μ,fun q=>inv _ (equiv q),?_⟩
  filter_upwards [proper] with c hc
  intro x y edge
  exact hc _ _ ((mem ..).mpr ((SimpleGraph.map_adj' ..).mpr ⟨separate x y edge,x,y,edge,rfl,rfl⟩))

#print axioms orbit_coloring
end WellNestedWordProblem.CubicalGeometry.WallColoring
