import WellNestedWordProblem.RelativeSurfaceMaps.IndexedPeripheralGraphs
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedLoopGroups

/-! A based loop in an indexed graph lives in the original component
of the basepoint, and this identification respects projections. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E K : Type} [Finite K] {w : Multiword I E}
variable (H : K → PeripheralGraph w) (k : K)

local notation "U" => indexed H

private abbrev includeEdge : (H k).E' → (U).E' :=
  Sigma.mk (β := fun j => (H j).E') k

private theorem include_indexed_trace {a b : (H k).V} {p : Word (H k).E'}
    (walk : Trace (H k).src (H k).dst a p b) :
    Trace (U).src (U).dst ⟨k,a⟩ (rename (includeEdge H k) p) ⟨k,b⟩ := by
  induction walk with
  | nil v => exact .nil _
  | cons d p v rest ih =>
    rcases d with ⟨e,bit⟩
    cases bit
    · exact .cons (includeEdge H k e,false) _ _ ih
    · exact .cons (includeEdge H k e,true) _ _ ih

private theorem lift_indexed_trace {u v : (U).V} {p : Word (U).E'}
    (walk : Trace (U).src (U).dst u p v) :
    ∀ a : (H k).V, u = ⟨k,a⟩ →
      ∃ (b : (H k).V) (q : Word (H k).E'), v = ⟨k,b⟩ ∧
        Trace (H k).src (H k).dst a q b ∧ rename (includeEdge H k) q = p := by
  induction walk with
  | nil v =>
    intro a here
    exact ⟨a,[],here,.nil _,rfl⟩
  | cons d p v rest ih =>
    rcases d with ⟨⟨j,e⟩,bit⟩
    intro a here
    have near := (indexed_initial H j (e,bit)).symm.trans here
    have same : j = k := congrArg Sigma.fst near
    subst j
    have origin : initialEnd (H k).src (H k).dst (e,bit) = a :=
      (Sigma.mk.inj_iff.mp near).2.eq
    have far := indexed_initial H k (flip (e,bit))
    obtain ⟨b,q,ends,runs,spells⟩ := ih _ far
    refine ⟨b,(e,bit)::q,ends,?_,?_⟩
    · exact origin ▸ Trace.cons (e,bit) q b runs
    · exact congrArg (List.cons (includeEdge H k e,bit)) spells

private theorem indexed_read (p : Word (H k).E') :
    FreeGroup.map (includeEdge H k) (value FreeGroup.of p) =
      value FreeGroup.of (rename (includeEdge H k) p) := by
  rw [← val_map,rename_value]
  apply congrArg (fun f => value f p)
  funext e
  exact FreeGroup.map.of

def indexedLoopMap (u : (H k).V) : (H k).loopGroup u →* (U).loopGroup ⟨k,u⟩ where
  toFun x := ⟨FreeGroup.map (includeEdge H k) x.val, by
    obtain ⟨p,walk,reads⟩ := x.property
    change value FreeGroup.of p = x.val at reads
    exact ⟨rename (includeEdge H k) p,include_indexed_trace H k walk,
      (indexed_read H k p).symm.trans (congrArg (FreeGroup.map (includeEdge H k)) reads)⟩⟩
  map_one' := Subtype.ext (map_one (FreeGroup.map _))
  map_mul' x y := Subtype.ext (map_mul (FreeGroup.map _) x.val y.val)

theorem indexedLoopMap_bijective (u : (H k).V) :
    Function.Bijective (indexedLoopMap H k u) := by
  constructor
  · intro x y equal
    apply Subtype.ext
    refine FreeGroup.map_injective (f := includeEdge H k) ?_ (congrArg Subtype.val equal)
    intro a b eq
    exact (Sigma.mk.inj_iff.mp eq).2.eq
  · intro x
    obtain ⟨p,walk,reads⟩ := x.property
    change value FreeGroup.of p = x.val at reads
    obtain ⟨b,q,atEnd,up,literal⟩ := lift_indexed_trace H k walk u rfl
    have endAtU : u = b := (Sigma.mk.inj_iff.mp atEnd).2.eq
    let y : (H k).loopGroup u := ⟨value FreeGroup.of q,⟨q,endAtU.symm ▸ up,rfl⟩⟩
    refine ⟨y,Subtype.ext ?_⟩
    change FreeGroup.map (includeEdge H k) (value FreeGroup.of q) = x.val
    rw [indexed_read H k,literal,reads]

namespace Projection

variable {H} {G : K → PeripheralGraph w} (P : ∀ k, Projection (H k) (G k))

theorem indexed_loopMap (u : (H k).V) :
    ((Projection.indexed P).loopMap ⟨k,u⟩).comp (indexedLoopMap H k u) =
      (indexedLoopMap G k ((P k).vertexMap u)).comp ((P k).loopMap u) := by
  have equal : (Projection.indexed P).edgeHom.comp (FreeGroup.map (includeEdge H k)) =
      (FreeGroup.map (includeEdge G k)).comp (P k).edgeHom := by
    apply FreeGroup.ext_hom
    intro e
    let lhs := (Projection.indexed P).edgeMap
    let rhs := (P k).edgeMap
    change FreeGroup.lift (FreeGroup.of ∘ lhs) (FreeGroup.map (includeEdge H k) (FreeGroup.of e)) =
      FreeGroup.map (includeEdge G k) (FreeGroup.lift (FreeGroup.of ∘ rhs) (FreeGroup.of e))
    rw [FreeGroup.map.of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact FreeGroup.map.of.symm
  apply MonoidHom.ext
  intro a
  exact Subtype.ext (DFunLike.congr_fun equal a.val)

theorem indexed_loopMap_injective
    (h : ∀ k u, Function.Injective ((P k).loopMap u)) (v : (PeripheralGraph.indexed H).V) :
    Function.Injective ((Projection.indexed P).loopMap v) := by
  rcases v with ⟨k,u⟩
  intro a b equal
  obtain ⟨x,rfl⟩ := (indexedLoopMap_bijective H k u).surjective a
  obtain ⟨y,rfl⟩ := (indexedLoopMap_bijective H k u).surjective b
  have commute (z : (H k).loopGroup u) :=
    DFunLike.congr_fun (indexed_loopMap k P u) z
  have localEq := (indexedLoopMap_bijective G k ((P k).vertexMap u)).injective
    ((commute x).symm.trans (equal.trans (commute y)))
  exact congrArg (indexedLoopMap H k u) (h k u localEq)

end Projection
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.indexedLoopMap_bijective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.indexed_loopMap
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.indexed_loopMap_injective
