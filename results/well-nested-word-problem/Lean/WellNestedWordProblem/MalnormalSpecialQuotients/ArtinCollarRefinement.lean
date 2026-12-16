import WellNestedWordProblem.MalnormalSpecialQuotients.ExactHorizontalCollarSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinInheritedWallSpread

/-! Finite voltage refinement keeps the developed coordinates.
All bounds for the original collar geometry and horizontal
separation therefore remain valid after choosing the spacing. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V U I : Type} {E : L→L→Prop} {X : Local E V} {Y : Local E U} {o : V} {p : U}
variable (e : sites X o≃sites Y p)
variable (coord : ∀ x,(e x).val=x.val)

include coord in
theorem refined_development_isometric (x y : sites X o) :
    (metric Y p).d (e x) (e y)=(metric X o).d x y := by
  change dist E (e x).val (e y).val=dist E x.val y.val
  rw [coord,coord]

include coord in
theorem refined_convex_collar (C : Set (sites X o)) (convex : Convex (metric X o) C) :
    Convex (metric Y p) (e '' C) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u between
  obtain ⟨z,rfl⟩ := e.surjective u
  rw [refined_development_isometric e coord,refined_development_isometric e coord,
    refined_development_isometric e coord] at between
  exact ⟨z,convex x hx y hy z between,rfl⟩

include coord in
theorem refined_collar_neighborhood (C : Set (sites X o)) (r : ℕ) (x : sites X o) :
    e x∈Superconvex.neighborhood (metric Y p) (e '' C) r ↔ x∈Superconvex.neighborhood (metric X o) C r := by
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,dist⟩
    exact ⟨y,hy,(refined_development_isometric e coord x y) ▸ dist⟩
  · rintro ⟨y,hy,dist⟩
    exact ⟨e y,⟨y,hy,rfl⟩,by rwa [refined_development_isometric e coord]⟩

include coord in
theorem refined_collar_overlap (A B : Set (sites X o)) (r M : ℕ)
    (overlap : OverlapBound (metric X o) A B r M) :
    OverlapBound (metric Y p) (e '' A) (e '' B) r M := by
  intro x hx y hy
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  rw [refined_development_isometric e coord]
  exact overlap u ⟨(refined_collar_neighborhood e coord A r u).mp hx.1,
    (refined_collar_neighborhood e coord B r u).mp hx.2⟩ v
    ⟨(refined_collar_neighborhood e coord A r v).mp hy.1,
      (refined_collar_neighborhood e coord B r v).mp hy.2⟩

include coord in
theorem refined_horizontal_wall_separation (C : I→Set (sites X o))
    (active : (a : L)→I→Index E a→Prop) (κ J : ℕ) (old : UniformHorizontalCut C active κ J) :
    UniformHorizontalCut (fun i=>e '' C i) active κ J := by
  have sign (w : PhysicalWall E) (x : sites X o) :
      developedArtinSign w (e x)=developedArtinSign w x := by
    change nativeArtinSign w (e x).val=nativeArtinSign w x.val
    rw [coord]
  have support (w : PhysicalWall E) : developedNativeSupport (X:=Y) (o:=p) w=
      e '' developedNativeSupport (X:=X) (o:=o) w := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    change (e x).val∈nativeArtinSupport w ↔ e x∈e '' developedNativeSupport w
    rw [coord]
    constructor
    · exact fun h=>⟨x,h,rfl⟩
    · rintro ⟨z,h,mem⟩
      exact e.injective mem ▸ h
  rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hd
  rw [refined_development_isometric e coord] at hd
  obtain ⟨w,retained,left,right,apart⟩ := old i x hx y hy hd
  refine ⟨w,retained,?_ ,?_ ,?_⟩
  · intro test
    apply left
    change e x∈Superconvex.neighborhood (metric Y p) (developedNativeSupport w) (2*κ) at test
    rw [support w,refined_collar_neighborhood e coord] at test
    exact test
  · intro test
    apply right
    change e y∈Superconvex.neighborhood (metric Y p) (developedNativeSupport w) (2*κ) at test
    rw [support w,refined_collar_neighborhood e coord] at test
    exact test
  · intro x' y' nearX nearY
    obtain ⟨u,rfl⟩ := e.surjective x'
    obtain ⟨v,rfl⟩ := e.surjective y'
    rw [refined_development_isometric e coord] at nearX nearY
    rw [sign,sign]
    exact apart u v nearX nearY

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.refined_horizontal_wall_separation
