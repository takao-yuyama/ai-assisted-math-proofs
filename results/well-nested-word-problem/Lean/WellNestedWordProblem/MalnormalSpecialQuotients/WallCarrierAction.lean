import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalWallTranslation
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexWallOrigins
import WellNestedWordProblem.MalnormalSpecialQuotients.WallTranslationOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexHull

/-! The deck action preserves the incidence of physical walls
and convex carriers. A convex carrier with a cocompact stabilizer
has finitely many incident wall orbits under that stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {L V : Type} {E : L → L → Prop} (X : Local E V) (o : V)

@[instance_reducible] def deckWallAction : MulAction (loops X o) (PhysicalWall E) :=
  MulAction.compHom _ (loops X o).subtype

local instance deckOnSites : MulAction (loops X o) (sites X o) := Development.deck X o

attribute [local instance] deckWallAction

theorem deck_wall_at_origin (g : loops X o) (a : L) (x : sites X o) :
    g•(⟨a,QuotientGroup.mk x.val⟩ : PhysicalWall E) =
      ⟨a,QuotientGroup.mk ((g•x : sites X o).val)⟩ := rfl

private theorem cuts_iff_opposite (w : PhysicalWall E) (A : Set (sites X o)) :
    wallCuts w A ↔ ∃ x∈A, ∃ y∈A,
      physicalSide E w.1 w.2 x.val ≠ physicalSide E w.1 w.2 y.val := by
  constructor
  · intro cuts
    obtain ⟨u,hu,su⟩ := cuts false
    obtain ⟨v,hv,sv⟩ := cuts true
    exact ⟨u,hu,v,hv,by rw [su,sv]; decide⟩
  · rintro ⟨u,hu,v,hv,sep⟩ s
    by_cases side : physicalSide E w.1 w.2 u.val=s
    · exact ⟨u,hu,side⟩
    · refine ⟨v,hv,?_⟩
      cases s <;> cases h₁ : physicalSide E w.1 w.2 u.val <;>
        cases h₂ : physicalSide E w.1 w.2 v.val <;> simp_all

/-- The side separation relation is invariant when both the wall
and a subset of the development are moved by a deck element. -/
theorem wall_cuts_deck_translate (g : loops X o) (w : PhysicalWall E) (A : Set (sites X o)) :
    wallCuts (g•w) (g•A) ↔ wallCuts w A := by
  obtain ⟨a,q⟩ := w
  rw [cuts_iff_opposite,cuts_iff_opposite]
  have sep (x y : sites X o) :
      (physicalSide E (g•(⟨a,q⟩ : PhysicalWall E)).1 (g•(⟨a,q⟩ : PhysicalWall E)).2 (g•x).val ≠
        physicalSide E (g•(⟨a,q⟩ : PhysicalWall E)).1 (g•(⟨a,q⟩ : PhysicalWall E)).2 (g•y).val) ↔
      physicalSide E a q x.val ≠ physicalSide E a q y.val :=
    physical_separation_translate a g.val q x.val y.val
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,away⟩
    exact ⟨x,hx,y,hy,(sep x y).mp away⟩
  · rintro ⟨x,hx,y,hy,away⟩
    exact ⟨g•x,⟨x,hx,rfl⟩,g•y,⟨y,hy,rfl⟩,(sep x y).mpr away⟩

theorem wall_cuts_has_origin [Finite V] {A : Set (sites X o)} (convex : Convex (metric X o) A)
    (w : PhysicalWall E) (ir : ¬E w.1 w.1) (cut : wallCuts w A) :
    ∃ x∈A, (⟨w.1,QuotientGroup.mk x.val⟩ : PhysicalWall E)=w := by
  obtain ⟨a,q⟩ := w
  have ambient : Convex (wordMetric E) (Subtype.val '' A) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z between
    let s : sites X o := ⟨z,metric_convex X o x.property y.property between⟩
    exact ⟨s,convex x hx y hy s between,rfl⟩
  obtain ⟨x,hx,y,hy,away⟩ := (cuts_iff_opposite X o ⟨a,q⟩ A).mp cut
  obtain ⟨z,⟨s,hs,rfl⟩,read⟩ := physical_origin_in_convex_carrier E a q ambient ir
    (show x.val∈Subtype.val '' A from ⟨x,hx,rfl⟩)
    (show y.val∈Subtype.val '' A from ⟨y,hy,rfl⟩) away
  exact ⟨s,hs,congrArg (Sigma.mk a) read⟩

/-- The finite ball about a point supplies representatives
for the incident physical walls of a convex carrier. -/
theorem finitely_many_incident_wall_orbits [Fintype L] [Finite V] (A : Set (sites X o))
    (convex : Convex (metric X o) A) (ir : ∀ a, ¬E a a) (root : sites X o) (R : ℕ)
    (near : ∀ x∈A, ∃ h ∈ MulAction.stabilizer (loops X o) A, (metric X o).d x (h•root)≤R) :
    ∃ F : Finset (PhysicalWall E), ∀ w, wallCuts w A →
      ∃ h ∈ MulAction.stabilizer (loops X o) A, h•w∈F := by
  classical
  let ball := (ball_finite X o root R).toFinset
  let mark (p : L × sites X o) : PhysicalWall E := ⟨p.1,QuotientGroup.mk p.2.val⟩
  refine ⟨((Finset.univ : Finset L) ×ˢ ball).image mark,?_⟩
  intro w cut
  obtain ⟨x,hx,same⟩ := wall_cuts_has_origin X o convex w (ir w.1) cut
  obtain ⟨g,hg,dist_⟩ := near x hx
  let y : sites X o := g⁻¹•x
  have d : (metric X o).d root y≤R := by
    have step := ArtinHull.translate_dist g.val y.val root.val
    have atX : g•y=x := smul_inv_smul g x
    change (metric X o).d (g•y) (g•root)=(metric X o).d y root at step
    rw [atX,(metric X o).symm y root] at step
    exact step ▸ dist_
  have translated : mark (w.1,y)=g⁻¹•w := by
    calc
      mark (w.1,y) = g⁻¹•(⟨w.1,QuotientGroup.mk x.val⟩ : PhysicalWall E) :=
        (deck_wall_at_origin X o g⁻¹ w.1 x).symm
      _ = g⁻¹•w := congrArg (g⁻¹•·) same
  exact ⟨g⁻¹,(MulAction.stabilizer (loops X o) A).inv_mem hg,
    Finset.mem_image.mpr ⟨(w.1,y),Finset.mem_product.mpr
      ⟨Finset.mem_univ _,(ball_finite X o root R).mem_toFinset.mpr d⟩,translated⟩⟩

/-- The wall-contact translations of a convex carrier form a finite
union of double cosets of the physical wall and carrier stabilizers. -/
theorem finite_wall_contact_double_cosets [Fintype L] [Finite V] (A : Set (sites X o))
    (convex : Convex (metric X o) A) (ir : ∀ a, ¬E a a) (root : sites X o) (R : ℕ)
    (near : ∀ x∈A, ∃ h ∈ MulAction.stabilizer (loops X o) A, (metric X o).d x (h•root)≤R)
    (w : PhysicalWall E) :
    ∃ (J : Type) (_ : Finite J) (t : J → loops X o),
      wallTranslations (wallCuts (X := X) (o := o)) w A =
        ⋃ j, doubleCosetSet (MulAction.stabilizer (loops X o) w)
          (MulAction.stabilizer (loops X o) A) (t j) := by
  classical
  obtain ⟨F,all⟩ := finitely_many_incident_wall_orbits X o A convex ir root R near
  let J := {u : F // wallCuts u.val A ∧ ∃ g : loops X o, g•u.val=w}
  let t (j : J) := j.property.2.choose
  refine ⟨J,inferInstanceAs (Finite {u : F // wallCuts u.val A ∧ ∃ g : loops X o, g•u.val=w}),t,?_⟩
  apply wall_translations_are_double_cosets _ (wall_cuts_deck_translate X o) w A
    (fun j : J => j.val.val) t (fun j => j.property.1) (fun j => j.property.2.choose_spec)
  intro v cut reach
  obtain ⟨g,hg,small⟩ := all v cut
  have gA : g•A=A := MulAction.mem_stabilizer_iff.mp hg
  have vA : wallCuts (g•v) A := by
    rw [←gA]
    exact (wall_cuts_deck_translate X o g v A).mpr cut
  obtain ⟨r,hr⟩ := reach
  have reaches : (r*g⁻¹)•(g•v)=w := by rw [mul_smul,inv_smul_smul,hr]
  exact ⟨⟨⟨g•v,small⟩,vA,r*g⁻¹,reaches⟩,g,hg,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.wall_cuts_deck_translate
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_wall_contact_double_cosets
