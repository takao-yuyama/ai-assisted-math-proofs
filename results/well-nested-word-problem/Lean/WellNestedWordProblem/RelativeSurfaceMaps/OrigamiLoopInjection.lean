import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiPushFold
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiPathLifting
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiFoldLoops
import WellNestedWordProblem.RelativeSurfaceMaps.ImmersionLoopMap

/-! The quotient of an essential origami is injective on based loop
groups. We induct on the number of physical edges in the source. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

private theorem inject_with_bound (fuel : ℕ) (H : PeripheralGraph w)
    (bound : Nat.card H.E' ≤ fuel) (A : Origami H) (essential : A.Essential)
    (separated : A.SeparatesVisits) (u : H.V) :
    Function.Injective ((A.projection (A.global_of_local essential.local_consistency) separated).loopMap u) := by
  classical
  by_cases found : ∃ a b : Lit H.E', a ≠ b ∧
      initialEnd H.src H.dst a = initialEnd H.src H.dst b ∧ A.edgeComponent a = A.edgeComponent b
  · obtain ⟨a, b, distinct, atSame, sameImage⟩ := found
    let F : A.FoldStep := ⟨a,b,distinct,atSame,A.open_of_same_origin essential atSame sameImage⟩
    let P := (F.fold essential separated).projection
    let A' := F.pushed essential separated
    have card := F.card_physical_edges essential separated
    have less : Nat.card (F.folded essential separated).E' ≤ fuel - 1 := by omega
    have positive : 0 < fuel := by omega
    have next := inject_with_bound (fuel - 1) (F.folded essential separated) less A'
      (F.pushed_essential essential separated) (F.pushed_separates essential separated) (P.vertexMap u)
    have composite : Function.Injective ((P.trans
        (A'.projection (A'.global_of_local (F.pushed_local essential separated))
          (F.pushed_separates essential separated))).loopMap u) := by
      rw [Projection.loopMap_trans]
      exact next.comp (F.fold_loopMap_injective essential separated u)
    rw [← F.quotient_factorization essential separated, Projection.loopMap_trans] at composite
    intro x y eq
    exact composite (congrArg ((F.quotientProjection essential separated).loopMap (A.vertexComponent u)) eq)
  · let P := A.projection (A.global_of_local essential.local_consistency) separated
    apply P.loopMap_injective_of_folded _ u
    have equal (a b : Lit H.E')
        (same : initialEnd H.src H.dst a = initialEnd H.src H.dst b)
        (image : A.edgeComponent a = A.edgeComponent b) : a = b := by
      by_contra eq
      exact found ⟨a,b,eq,same,image⟩
    constructor
    · intro a b same origin
      have comp : A.edgeComponent (a,true) = A.edgeComponent (b,true) := congrArg Subtype.val same
      exact congrArg Prod.fst (equal (a,true) (b,true) origin comp)
    · intro a b same origin
      have comp : A.edgeComponent (a,true) = A.edgeComponent (b,true) := congrArg Subtype.val same
      have rev : A.edgeComponent (a,false) = A.edgeComponent (b,false) := by
        change A.edgeComponent (flip (a,true)) = A.edgeComponent (flip (b,true))
        simpa only [A.reverseEdge_mk] using congrArg A.reverseEdge comp
      exact congrArg Prod.fst (equal (a,false) (b,false) origin rev)
termination_by fuel
decreasing_by omega

/-- The actual quotient map of an essential labelled origami
induces an injection on the based loop group at every vertex. -/
theorem quotient_loopMap_injective {H : PeripheralGraph w} (A : Origami H)
    (essential : A.Essential) (separated : A.SeparatesVisits) (u : H.V) :
    Function.Injective ((A.projection (A.global_of_local essential.local_consistency) separated).loopMap u) :=
  inject_with_bound (Nat.card H.E') H le_rfl A essential separated u

/-- A certificate for a projection that factors as an origami
quotient followed by a locally injective graph map. -/
theorem factor_loopMap_injective {H G : PeripheralGraph w} (A : Origami H)
    (essential : A.Essential) (separated : A.SeparatesVisits)
    (after : Projection (A.quotient (A.global_of_local essential.local_consistency) separated) G)
    (immersed : Folded (A.quotient (A.global_of_local essential.local_consistency) separated).src
      (A.quotient (A.global_of_local essential.local_consistency) separated).dst after.edgeMap)
    (u : H.V) :
    Function.Injective (((A.projection (A.global_of_local essential.local_consistency) separated).trans
      after).loopMap u) := by
  rw [Projection.loopMap_trans]
  exact (after.loopMap_injective_of_folded immersed _).comp (A.quotient_loopMap_injective essential separated u)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.quotient_loopMap_injective

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.factor_loopMap_injective

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}

/-- An injective projection can only fold two distinct germs when
their terminal vertices are distinct. -/
theorem distinct_terminals_of_loopMap_injective (P : Projection H G) {a b : Lit H.E'}
    (injective : Function.Injective (P.loopMap (initialEnd H.src H.dst a)))
    (different : a ≠ b) (origin : initialEnd H.src H.dst a = initialEnd H.src H.dst b)
    (image : P.dartMap a = P.dartMap b) :
    initialEnd H.src H.dst (flip a) ≠ initialEnd H.src H.dst (flip b) := by
  intro terminal
  let u := initialEnd H.src H.dst a
  have finish : Trace H.src H.dst (initialEnd H.src H.dst (flip a)) [flip b] u := by
    simpa only [flip_twice, u, origin, terminal] using
      WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.single_trace H.src H.dst (flip b)
  let y : H.loopGroup u := ⟨value FreeGroup.of [a,flip b], ⟨[a,flip b], .cons a _ u finish, rfl⟩⟩
  have agrees : lit (FreeGroup.of ∘ P.edgeMap) a = lit (FreeGroup.of ∘ P.edgeMap) b :=
    congrArg (lit (FreeGroup.of : G.E' → FreeGroup G.E')) image
  have killed : P.loopMap u y = 1 := by
    apply Subtype.ext
    change P.edgeHom (value FreeGroup.of [a,flip b]) = 1
    rw [P.edge_value]
    simp only [val_cons, val_nil, mul_one, lit_flip, agrees, mul_inv_cancel]
  have trivial : y = 1 := injective (killed.trans (map_one _).symm)
  have read : value FreeGroup.of [a,flip b] = 1 := congrArg Subtype.val trivial
  have letters : lit FreeGroup.of a = lit FreeGroup.of b := by
    have eq : lit FreeGroup.of a * (lit FreeGroup.of b)⁻¹ = 1 := by
      simpa only [val_cons, val_nil, mul_one, lit_flip] using read
    exact mul_right_cancel (eq.trans (mul_inv_cancel _).symm)
  have sign : a.2 = b.2 := congrArg (fun d : Lit G.E' => d.2) image
  change signed a.2 (FreeGroup.of a.1) = signed b.2 (FreeGroup.of b.1) at letters
  rw [← sign] at letters
  have edge : FreeGroup.of a.1 = FreeGroup.of b.1 := by
    simpa only [signed_twice] using congrArg (signed a.2) letters
  exact different (Prod.ext (FreeGroup.of_injective edge) sign)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.distinct_terminals_of_loopMap_injective
