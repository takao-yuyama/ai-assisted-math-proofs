import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralConnectedPart
import WellNestedWordProblem.RelativeSurfaceMaps.LoopBasis

/-! Restricting to an edge-closed region preserves the entire physical
loop group at a basepoint in that region. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (S : Set G.V) (closed : G.EdgeClosed S)

local notation "H" => G.restrict S closed

private theorem forget_restricted_trace {u v : (H).V} {p : Word (H).E'}
    (walk : Trace (H).src (H).dst u p v) :
    Trace G.src G.dst u.val (rename Subtype.val p) v.val := by
  induction walk with
  | nil v => exact .nil _
  | cons d p v rest ih =>
    rcases d with ⟨e,b⟩
    cases b
    · exact .cons (e.val,false) _ _ ih
    · exact .cons (e.val,true) _ _ ih

/-- Every physical walk started inside an edge-closed region has a
lift to that region with the same signed edge word. -/
theorem restrict_trace {u v : G.V} {p : Word G.E'} (walk : Trace G.src G.dst u p v)
    (at_ : u ∈ S) :
    ∃ there : v ∈ S, ∃ q : Word (H).E',
      Trace (H).src (H).dst ⟨u,at_⟩ q ⟨v,there⟩ ∧ rename Subtype.val q = p := by
  induction walk with
  | nil v => exact ⟨at_,[],.nil _,rfl⟩
  | cons d p v rest ih =>
    rcases d with ⟨e,b⟩
    cases b
    · have near : G.src e ∈ S := (closed e).mpr at_
      let a : (H).E' := ⟨e,near⟩
      obtain ⟨there,q,hq,reads⟩ := ih near
      refine ⟨there,(a,false)::q,.cons (a,false) q _ hq,?_⟩
      change (e,false) :: rename Subtype.val q = (e,false) :: p
      rw [reads]
    · have near : G.src e ∈ S := at_
      let a : (H).E' := ⟨e,near⟩
      obtain ⟨there,q,hq,reads⟩ := ih ((closed e).mp near)
      refine ⟨there,(a,true)::q,.cons (a,true) q _ hq,?_⟩
      change (e,true) :: rename Subtype.val q = (e,true) :: p
      rw [reads]

private theorem restrict_read (p : Word (H).E') :
    FreeGroup.map (Subtype.val : (H).E' → G.E') (value FreeGroup.of p) =
      value FreeGroup.of (rename Subtype.val p) := by
  let name : (H).E' → G.E' := Subtype.val
  change FreeGroup.map name (value FreeGroup.of p) = value FreeGroup.of (rename name p)
  calc
    _ = value (FreeGroup.map name ∘ FreeGroup.of) p := (val_map _ _ _).symm
    _ = value (FreeGroup.of ∘ name) p := by
      apply congrArg (fun f => value f p)
      funext e
      exact FreeGroup.map.of
    _ = _ := (rename_value name FreeGroup.of p).symm

/-- The inclusion of the physical edges, on based loop groups. -/
def restrictLoopMap (u : (H).V) : (H).loopGroup u →* G.loopGroup u.val where
  toFun x := ⟨FreeGroup.map (Subtype.val : (H).E' → G.E') x.val, by
    obtain ⟨p,walk,reads⟩ := x.property
    change value FreeGroup.of p = x.val at reads
    exact ⟨rename Subtype.val p,G.forget_restricted_trace S closed walk,
      (G.restrict_read S closed p).symm.trans (congrArg (FreeGroup.map Subtype.val) reads)⟩⟩
  map_one' := Subtype.ext (map_one (FreeGroup.map _))
  map_mul' x y := Subtype.ext (map_mul (FreeGroup.map _) x.val y.val)

theorem restrictLoopMap_bijective (u : (H).V) :
    Function.Bijective (G.restrictLoopMap S closed u) := by
  constructor
  · intro x y h
    exact Subtype.ext (FreeGroup.map_injective Subtype.val_injective (congrArg Subtype.val h))
  · intro x
    obtain ⟨p,walk,reads⟩ := x.property
    change value FreeGroup.of p = x.val at reads
    obtain ⟨_,q,lift,literal⟩ := G.restrict_trace S closed walk u.property
    let y : (H).loopGroup u := ⟨value FreeGroup.of q,⟨q,lift,rfl⟩⟩
    refine ⟨y,Subtype.ext ?_⟩
    change FreeGroup.map Subtype.val (value FreeGroup.of q) = x.val
    rw [G.restrict_read S closed,literal,reads]

/-- A based loop gets the same signed edge value in the whole graph. -/
noncomputable def restrictLoopEquiv (u : (H).V) : (H).loopGroup u ≃* G.loopGroup u.val :=
  MulEquiv.ofBijective (G.restrictLoopMap S closed u) (G.restrictLoopMap_bijective S closed u)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.restrict_trace
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.restrictLoopMap_bijective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.restrictLoopEquiv
