import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredPhysicalWallLabels

/-! Preferred boundary values are the quotients of the developed
vertices and tangents by their deck relations. A common chart
descends via equality of these relations. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section

variable {A U V : Type}

theorem equiv_of_surjections_with_equal_fibers (left : A → U) (right : A → V)
    (ontoLeft : Function.Surjective left) (ontoRight : Function.Surjective right)
    (same : ∀ x y,left x=left y ↔ right x=right y) :
    ∃ e : U ≃ V,∀ x,e (left x)=right x := by
  classical
  let a (u : U) := (ontoLeft u).choose
  have read (u : U) := (ontoLeft u).choose_spec
  let f (u : U) := right (a u)
  have eq (x : A) : f (left x)=right x := (same (a (left x)) x).mp (read (left x))
  have inj : Function.Injective f := by
    intro u v val
    exact (read u).symm.trans (((same (a u) (a v)).mpr val).trans (read v))
  have onto : Function.Surjective f := by
    intro v
    obtain ⟨x,rfl⟩ := ontoRight v
    exact ⟨left x,eq x⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,eq⟩

theorem bool_constant_on_fibers_descends {f : A → U} (onto : Function.Surjective f)
    (b : A → Bool) (stable : ∀ x y,f x=f y → b x=b y) :
    ∃ s : U → Bool,∀ x,s (f x)=b x := by
  classical
  let s (u : U) := b (onto u).choose
  exact ⟨s,fun x=>stable _ _ (onto (f x)).choose_spec⟩

variable {L M U' V' : Type} [Finite U'] [Finite V']
variable {E : L → L → Prop} {F : M → M → Prop}
variable (X : Local E U') (Y : Local F V') (o : U') (p : V')
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreferredBoundaryCommonVertices : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreferredBoundaryCommonVertices_1 : MulAction (loops Y p) (sites Y p) := Development.deck Y p

variable {K : Subgroup (Artin E)} {J : Subgroup (Artin F)}
variable {S : Set (sites X o)} {T : Set (sites Y p)}
variable (P : PreferredBasedCarrierModel X o K S) (Q : PreferredBasedCarrierModel Y p J T)
variable {rootX : baseSite X o∈S} {rootY : baseSite Y p∈T}
variable (C : PreferredCarrierCoordinates X o P rootX) (D : PreferredCarrierCoordinates Y p Q rootY)

theorem preferred_vertices_from_common_developed_chart (chart : S ≃ T)
    (base : chart ⟨baseSite X o,rootX⟩=⟨baseSite Y p,rootY⟩)
    (same : ∀ u v : S, (∃ k∈preferredBoundary X o K S,k • v.val=u.val) ↔
      (∃ k∈preferredBoundary Y p J T,k • (chart v).val=(chart u).val)) :
    ∃ e : P.model.W≃Q.model.W,e P.base=Q.base ∧ ∀ x : S,e (C.site x)=D.site (chart x) := by
  obtain ⟨e,move⟩ := equiv_of_surjections_with_equal_fibers C.site (D.site ∘ chart)
    C.onto (D.onto.comp chart.surjective) (fun x y=>
      (C.fibers x y).trans ((same x y).trans (D.fibers _ _).symm))
  exact ⟨e,by rw [←C.based,move]; exact (congrArg D.site base).trans D.based,move⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preferred_vertices_from_common_developed_chart
