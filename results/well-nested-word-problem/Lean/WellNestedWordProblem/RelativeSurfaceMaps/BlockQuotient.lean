import WellNestedWordProblem.RelativeSurfaceMaps.BlockOrigami
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiLoopInjection

/-! The assembled origami has the folded quotient and the graph counts
prescribed by the vertex blocks. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching

open SimpleGraph WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open scoped BigOperators

variable {I E U : Type} {w : Multiword I E} {B : U → VertexBlock w}
variable [Finite U] (M : Matching B)

private theorem peripheral_vertexBlock (s : Visits B) :
    M.vertexBlocks (M.origami.vertexComponent (M.peripheral.vertex s)) = s.1 :=
  (congrArg (fun v : PhysicalVertices B => M.vertexBlocks (M.origami.vertexComponent v))
    (M.visitDart_site s)).trans (M.vertexBlocks_mk _)

theorem origami_separates : M.origami.SeparatesVisits := by
  rintro ⟨u,s⟩ ⟨v,t⟩ location phase
  have atBlock : u = v := (M.peripheral_vertexBlock ⟨u,s⟩).symm.trans
    ((congrArg M.vertexBlocks location).trans (M.peripheral_vertexBlock ⟨v,t⟩))
  subst v
  obtain rfl : s = t := Subtype.ext phase
  rfl

noncomputable def gluedQuotient : PeripheralGraph w :=
  M.origami.quotient (M.origami.global_of_local M.origami_local) M.origami_separates

/-- At one quotient vertex, a direction determines at most one quotient dart. -/
theorem edgeComponent_eq_of_label {a d : Lit M.peripheral.E'}
    (atVertex : M.origami.vertexComponent (initialEnd M.peripheral.src M.peripheral.dst a) =
      M.origami.vertexComponent (initialEnd M.peripheral.src M.peripheral.dst d))
    (label : M.peripheral.dartLabel a = M.peripheral.dartLabel d) :
    M.origami.edgeComponent a = M.origami.edgeComponent d := by
  apply M.edgeBlocks.injective
  rw [M.edgeBlocks_mk a,M.edgeBlocks_mk d]
  have label' := (M.label_rawDart a).symm.trans (label.trans (M.label_rawDart d))
  have block (d : Lit M.peripheral.E') :
      M.vertexBlocks (M.origami.vertexComponent (initialEnd M.peripheral.src M.peripheral.dst d)) =
        (M.rawDart d).1 :=
    (congrArg (fun v : PhysicalVertices B => M.vertexBlocks (M.origami.vertexComponent v))
      (M.initial_rawDart d)).trans (M.vertexBlocks_mk _)
  have same := (block a).symm.trans ((congrArg M.vertexBlocks atVertex).trans (block d))
  rcases rawA : M.rawDart a with ⟨u,e⟩
  rcases rawD : M.rawDart d with ⟨v,f⟩
  rw [rawA,rawD] at same label'
  change u = v at same
  subst v
  have eq : (B u).label e = (B u).label f := label'
  exact Sigma.mk.inj_iff.mpr ⟨rfl,heq_of_eq ((B u).folded_labels eq)⟩

theorem gluedQuotient_folded :
    Folded M.gluedQuotient.src M.gluedQuotient.dst M.gluedQuotient.label := by
  let A := M.origami
  let global := A.global_of_local M.origami_local
  constructor
  · intro a d label site
    obtain ⟨e,rfl⟩ := A.positiveEdge_surjective a
    obtain ⟨f,rfl⟩ := A.positiveEdge_surjective d
    apply Subtype.ext
    exact M.edgeComponent_eq_of_label (a := (e,true)) (d := (f,true)) site (Prod.ext label rfl)
  · intro a d label site
    obtain ⟨e,rfl⟩ := A.positiveEdge_surjective a
    obtain ⟨f,rfl⟩ := A.positiveEdge_surjective d
    have origin : A.vertexComponent (M.peripheral.dst e) = A.vertexComponent (M.peripheral.dst f) :=
      (A.target_positiveEdge global e).symm.trans (site.trans (A.target_positiveEdge global f))
    have h := M.edgeComponent_eq_of_label (a := (e,false)) (d := (f,false)) origin (Prod.ext label rfl)
    apply Subtype.ext
    have revE : A.reverseEdge (A.edgeComponent (e,false)) = (A.positiveEdge e).val :=
      A.reverseEdge_mk (e,false)
    have revF : A.reverseEdge (A.edgeComponent (f,false)) = (A.positiveEdge f).val :=
      A.reverseEdge_mk (f,false)
    exact revE.symm.trans ((congrArg A.reverseEdge h).trans revF)

noncomputable def gluedProjection : M.peripheral.Projection M.gluedQuotient :=
  M.origami.projection (M.origami.global_of_local M.origami_local) M.origami_separates

theorem gluedProjection_loopMap_injective (u : M.peripheral.V) :
    Function.Injective (M.gluedProjection.loopMap u) :=
  M.origami.quotient_loopMap_injective M.origami_essential M.origami_separates u

@[simp] theorem gluedQuotient_vertexBlock (s : M.gluedQuotient.Visit) :
    M.vertexBlocks (M.gluedQuotient.vertex s) = s.1 :=
  (congrArg M.vertexBlocks (M.gluedProjection.vertex s).symm).trans (M.peripheral_vertexBlock s)

theorem gluedQuotient_used [Fintype I] (c : M.gluedQuotient.V) (t : Tag w) :
    t ∈ M.gluedQuotient.used c ↔ t ∈ (B (M.vertexBlocks c)).phases := by
  rw [M.gluedQuotient.mem_used]
  constructor
  · rintro ⟨s,site,phase⟩
    have atBlock := (M.gluedQuotient_vertexBlock s).symm.trans (congrArg M.vertexBlocks site)
    have atPhase : s.2.val = t := phase
    rw [← atBlock,← atPhase]
    exact s.2.property
  · intro used
    let s : M.gluedQuotient.Visit := ⟨M.vertexBlocks c,⟨t,used⟩⟩
    exact ⟨s,M.vertexBlocks.injective (M.gluedQuotient_vertexBlock s),rfl⟩

theorem gluedQuotient_eulerDefect : M.gluedQuotient.eulerDefect = M.peripheral.eulerDefect :=
  M.origami.quotient_eulerDefect M.origami_essential M.origami_separates

/-- The linear vertex-block weights compute twice the glued graph's
negative Euler characteristic. -/
theorem sum_block_euler [Fintype U] :
    (∑ u : U, ((Nat.card (B u).edgeIncidence.Component : ℤ) - 2)) =
      2 * M.peripheral.eulerDefect := by
  let : ∀ u : U, Finite (B u).edgeIncidence.Component := fun u =>
    Finite.of_surjective _ (B u).edgeComponent_surjective
  have edgeCount : (∑ u : U, Nat.card (B u).edgeIncidence.Component) = Nat.card M.origami.EdgeComponent :=
    (Nat.card_congr M.edgeBlocks |>.trans Nat.card_sigma).symm
  have localCounts : (∑ u : U, (Nat.card (B u).edgeIncidence.Component : ℤ)) =
      (Nat.card M.origami.EdgeComponent : ℤ) := by exact_mod_cast edgeCount
  have edges : (Nat.card M.origami.EdgeComponent : ℤ) = Nat.card M.origami.PositiveEdge +
      Nat.card M.origami.PositiveEdge := by exact_mod_cast M.origami.card_edgeComponents
  have vertexCount := Nat.card_congr M.vertexBlocks
  have unchanged := M.gluedQuotient_eulerDefect
  change (Nat.card M.origami.PositiveEdge : ℤ) - Nat.card M.origami.VertexComponent =
    M.peripheral.eulerDefect at unchanged
  rw [Finset.sum_sub_distrib, localCounts, edges, ← unchanged, vertexCount]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  omega

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.origami_separates
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.gluedQuotient_folded
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.gluedProjection_loopMap_injective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.gluedQuotient_used
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.sum_block_euler
