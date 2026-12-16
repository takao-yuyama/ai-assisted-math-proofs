import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexCarrierThickening
import WellNestedWordProblem.MalnormalSpecialQuotients.EmbeddedCarrierThickenings
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralModel
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOrbitMetric

/-! A bounded convex hull with a finite orbit bank gives the
actual compact local model of the group preserving it. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Finite I]
variable {E : L→L→Prop} (X : Local E V) (o : V) (e : G≃*loops X o)

def baseSite : sites X o := ⟨1,o,.nil o⟩

omit [Fintype L] [Finite V] [Finite I] in
theorem marked_deck_isometric (g : G) (x y : sites X o) :
    letI := markedDeckAction X o e
    (metric X o).d (g • x) (g • y)=(metric X o).d x y := by
  let _ := markedDeckAction X o e
  -- The translation calculation needs only cancellation in the Artin group.
  change ArtinWords.size E (((e g).val*x.val)⁻¹*((e g).val*y.val)) =
    ArtinWords.size E (x.val⁻¹*y.val)
  simp [mul_assoc]

omit [Finite V] [Finite I] in
theorem developed_metric_proper (x : sites X o) (R : ℕ) :
    {y | (metric X o).d y x≤R}.Finite :=
  (ball_finite X o x R).subset (fun y h => ((metric X o).symm x y).le.trans h)

theorem finite_model_of_based_orbit_hull (ir : ∀ a, ¬E a a)
    (C Q : ℕ) (hyp : Rips.FourPoint (metric X o) C) (H : Subgroup G) (u : I→sites X o) :
    letI := markedDeckAction X o e
    let S := orbitBank H u
    baseSite X o∈S → SetConvex (metric X o) S Q →
    ∃ P : Peripheral X, Finite P.W ∧ ∃ p : P.W, P.vertex p=o ∧
      loops P.Y p=H.map (inclusion X o e) ∧
      sites P.Y p=Subtype.val '' developedHull X o S := by
  classical
  let _ := markedDeckAction X o e
  let D := metric X o
  let S := orbitBank H u
  dsimp only
  intro base qc
  let A := developedHull X o S
  let Y : Set (Artin E) := Subtype.val '' A
  let J := H.map (inclusion X o e)
  have inside : Y⊆sites X o := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have convex : ArtinHull.Convex Y := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ m between
    let w : sites X o := ⟨m,metric_convex X o x.property y.property between⟩
    exact ⟨w,convex_developed_hull X o S x hx y hy w between,rfl⟩
  have one : (1 : Artin E)∈Y := ⟨baseSite X o,subset_developed_hull X o S base,rfl⟩
  have sub : J≤loops X o := by
    rintro _ ⟨g,_,rfl⟩
    exact (e g).property
  have stable : ∀ h : J, ∀ x∈Y, h.val*x∈Y := by
    rintro h _ ⟨y,hy,rfl⟩
    obtain ⟨g,hg,read⟩ := h.property
    have moved : (letI := Development.deck X o; (e g) • y)∈A :=
      deck_preserves_developed_hull X o S (e g) (fun x hx => orbit_bank_stable H u ⟨g,hg⟩ hx) y hy
    refine ⟨(letI := Development.deck X o; (e g) • y),moved,?_⟩
    exact congrArg (fun x : Artin E => x*y.val) read
  let R := Fintype.card L*(C+Q)
  obtain ⟨K,fK,v,cover⟩ := finite_orbit_bank_for_thickening
    (marked_deck_isometric X o e) (developed_metric_proper X o) H u R
  let _ : Finite K := fK
  let _ : Fintype K := Fintype.ofFinite K
  let F := (Finset.univ : Finset K).image (fun k => (v k).val)
  have compact (z : Y) : ∃ h : J, h.val*z.val∈F := by
    obtain ⟨x,hx,read⟩ := z.property
    have near : x∈orbitBank H v := cover.symm ▸
      (developed_hull_in_bounded_neighborhood X o C Q hyp S ⟨baseSite X o,base⟩ qc x hx)
    obtain ⟨i,g,move⟩ := near
    let h : J := ⟨inclusion X o e g.val⁻¹,⟨g.val⁻¹,H.inv_mem g.property,rfl⟩⟩
    refine ⟨h,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,?_⟩⟩
    have back : g.val⁻¹ • x=v i := by rw [←move,inv_smul_smul]
    rw [←read]
    exact (congrArg (fun x : sites X o => x.val) back).symm
  obtain ⟨P,fP,p,asBase,loops_,sites_,_⟩ :=
    finite_model_with_development X o ir J sub Y convex one inside stable F compact
  exact ⟨P,fP,p,asBase,loops_,sites_⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_model_of_based_orbit_hull
