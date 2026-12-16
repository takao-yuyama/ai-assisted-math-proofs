import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBoundaryCommonVertices
import WellNestedWordProblem.MalnormalSpecialQuotients.SignedCompletionChart

/-! A chart of developed carriers induces a signed chart of their
preferred finite boundaries. The only wall data needed are equality
of the tangent-wall orbit fibres and coherence of their signs. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L M U V : Type} [Finite U] [Finite V]
variable {E : L → L → Prop} {F : M → M → Prop}
variable {X : Local E U} {Y : Local F V} {o : U} {p : V}
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTSignedPreferredTangentChart : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTSignedPreferredTangentChart_1 : MulAction (loops Y p) (sites Y p) := Development.deck Y p
variable {K : Subgroup (Artin E)} {J : Subgroup (Artin F)}
variable {S : Set (sites X o)} {T : Set (sites Y p)}
variable {P : PreferredBasedCarrierModel X o K S} {Q : PreferredBasedCarrierModel Y p J T}
variable {rootX : baseSite X o∈S} {rootY : baseSite Y p∈T}
variable (C : PreferredCarrierCoordinates X o P rootX) (D : PreferredCarrierCoordinates Y p Q rootY)

theorem preferred_tangents_lift_all_positive_edges (a : Hyperplane P.model.Y) (u v : P.model.W) :
    (refined P.model.Y).edge a u v ↔
      ∃ d : CarrierTangent X o S, preferredTangentWall P C d=a ∧
        C.site (tangentInitial X o d)=u ∧ C.site (tangentTerminal X o d)=v := by
  constructor
  · rintro ⟨ed,lab⟩
    obtain ⟨x,y,l,r,move⟩ := (C.edges (DoubleDot.color P.model.Y a) u v).mp ed
    let d : DevelopedEdge X o (DoubleDot.color P.model.Y a) :=
      ⟨x.val,y.val,move,projects_edge X o _ x.val y.val move⟩
    let t : CarrierTangent X o S := ⟨_,d,x.property,y.property⟩
    refine ⟨t,?_,l,r⟩
    have eq : preferredTangentWall P C t=wall P.model.Y (DoubleDot.color P.model.Y a) ed := by
      dsimp [preferredTangentWall,wall]
      exact congrArg (Quot.mk (opposite P.model.Y)) (Subtype.ext (Prod.ext rfl (Prod.ext l r)))
    exact eq.trans lab
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact refines P.model.Y d.1 (preferredTangentEdge P C d)

include C D in
theorem signed_preferred_chart_from_tangents (chart : S ≃ T)
    (f : P.model.W ≃ Q.model.W) (vertices : ∀ x : S,f (C.site x)=D.site (chart x))
    (tangent : CarrierTangent X o S → CarrierTangent Y p T) (onto : Function.Surjective tangent)
    (positive : CarrierTangent X o S → Bool)
    (same : ∀ d e,preferredTangentWall P C d=preferredTangentWall P C e ↔
      preferredTangentWall Q D (tangent d)=preferredTangentWall Q D (tangent e))
    (constant : ∀ d e,preferredTangentWall P C d=preferredTangentWall P C e → positive d=positive e)
    (origins : ∀ d,chart (tangentInitial X o d)=
      if positive d then tangentInitial Y p (tangent d) else tangentTerminal Y p (tangent d))
    (ends : ∀ d,chart (tangentTerminal X o d)=
      if positive d then tangentTerminal Y p (tangent d) else tangentInitial Y p (tangent d)) :
    ∃ (b : Hyperplane P.model.Y ≃ Hyperplane Q.model.Y) (s : Hyperplane P.model.Y → Bool),
      (∀ d,b (preferredTangentWall P C d)=preferredTangentWall Q D (tangent d)) ∧
      (∀ d,s (preferredTangentWall P C d)=positive d) ∧
      ∀ a u v,(refined P.model.Y).edge a u v ↔
        chartEdge (refined Q.model.Y) (b a) (s a) (f u) (f v) := by
  obtain ⟨b,read⟩ := equiv_of_surjections_with_equal_fibers
    (preferredTangentWall P C) (preferredTangentWall Q D ∘ tangent)
    (preferred_tangent_wall_surjective P C) ((preferred_tangent_wall_surjective Q D).comp onto) same
  obtain ⟨s,sign⟩ := bool_constant_on_fibers_descends (preferred_tangent_wall_surjective P C) positive constant
  refine ⟨b,s,read,sign,?_⟩
  intro a u v
  let L (d : CarrierTangent X o S) := preferredTangentWall P C d
  let h (d : CarrierTangent X o S) := preferredTangentWall Q D (tangent d)
  have first (d : CarrierTangent X o S) := (vertices (tangentInitial X o d)).trans (congrArg D.site (origins d))
  have second (d : CarrierTangent X o S) := (vertices (tangentTerminal X o d)).trans (congrArg D.site (ends d))
  have forward (d : CarrierTangent X o S) :
      chartEdge (refined Q.model.Y) (h d) (positive d)
        (f (C.site (tangentInitial X o d))) (f (C.site (tangentTerminal X o d))) := by
    have ed := (preferred_tangents_lift_all_positive_edges D (h d) _ _).mpr ⟨tangent d,rfl,rfl,rfl⟩
    rw [first d,second d]
    cases small : positive d <;> simpa only [small, Bool.false_eq_true, ite_false, ite_true, chartEdge]
  constructor
  · intro edge
    obtain ⟨d,h,rfl,rfl⟩ := (preferred_tangents_lift_all_positive_edges C a u v).mp edge
    rw [←h,read,sign]
    exact forward d
  · intro edge
    have lift : ∃ t : CarrierTangent Y p T, preferredTangentWall Q D t=b a ∧
        D.site (tangentInitial Y p t)=(if s a then f u else f v) ∧
        D.site (tangentTerminal Y p t)=(if s a then f v else f u) := by
      apply (preferred_tangents_lift_all_positive_edges D _ _ _).mp
      cases h : s a <;> simpa only [chartEdge,h, Bool.false_eq_true, ite_false, ite_true] using edge
    obtain ⟨t,wall,l,r⟩ := lift
    obtain ⟨d,rfl⟩ := onto t
    have same : L d=a := b.injective ((read d).trans wall)
    have bit : positive d=s a := (sign d).symm.trans (congrArg s same)
    have atU : C.site (tangentInitial X o d)=u := by
      apply f.injective
      rw [first d,bit]
      cases h : s a <;> simp_all only [Bool.false_eq_true,ite_false,ite_true]
    have atV : C.site (tangentTerminal X o d)=v := by
      apply f.injective
      rw [second d,bit]
      cases h : s a <;> simp_all only [Bool.false_eq_true,ite_false,ite_true]
    exact (preferred_tangents_lift_all_positive_edges C _ _ _).mpr ⟨d,same,atU,atV⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.signed_preferred_chart_from_tangents
