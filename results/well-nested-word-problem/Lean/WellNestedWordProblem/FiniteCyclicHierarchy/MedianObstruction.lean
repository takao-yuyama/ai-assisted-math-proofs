import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionFaces
import WellNestedWordProblem.FiniteCyclicHierarchy.LinkCycleLive

/-! If every simple cone has a constant median, a single cone component
forces a global fixed point in the target tree. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)

local instance instMulActionV_wNCyclicHierarchyMedianObstruction : MulAction G S.V := S.vertexAction
local instance instMulActionFace_wNCyclicHierarchyMedianObstruction : MulAction G P.Face := P.faceAction

theorem median_obstruction (faces : Nonempty P.Face)
    (single : ∀ f g : P.Face, P.complex.cone f = P.complex.cone g)
    (retained : ∀ W : Finset P.Face, MinimalLive P.complex.FollowsFace W →
      ∀ f ∈ W, ∀ g ∈ W, P.complex.FollowsFace f g → L.faceMedian f = L.faceMedian g) : False := by
  have atFamily {W : Finset P.Face} (h : MinimalLive P.complex.FollowsFace W)
      {f g : P.Face} (hf : f ∈ W) (hg : g ∈ W) : L.faceMedian f = L.faceMedian g := by
    refine h.propagate (fun p => L.faceMedian f = L.faceMedian p) ⟨f, hf, rfl⟩ ?_ g hg
    intro p hp eq
    obtain ⟨q, hq, step⟩ := h.live.2 p hp
    exact ⟨q, hq, step, eq.trans (retained W h p hp q hq step)⟩
  have atStep {f g : P.Face} (step : P.complex.ConeStep f g) :
      L.faceMedian f = L.faceMedian g := by
    cases step with
    | rotate => exact (L.faceMedian_rotate _).symm
    | swap => exact (L.faceMedian_swap _).symm
    | @fan x b y z f g path =>
      by_cases same : y = z
      · subst z
        rfl
      · obtain ⟨W, alive, hf, hg⟩ := P.complex.fan_faces_in_minimal f g path same
        exact (atFamily alive hf hg).trans
          ((L.faceMedian_rotate (P.complex.swapFace (P.complex.ordered g))).trans
            (L.faceMedian_swap (P.complex.ordered g)))
  have all {f g : P.Face} (step : Relation.EqvGen P.complex.ConeStep f g) :
      L.faceMedian f = L.faceMedian g := by
    induction step with
    | rel _ _ step => exact atStep step
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  let f := faces.some
  refine S.unfixed ⟨L.faceMedian f, fun g => ?_⟩
  exact (L.faceMedian_move g f).symm.trans (all (Quotient.exact (s := P.complex.coneSetoid) (single (g • f) f)))

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Placement.median_obstruction
