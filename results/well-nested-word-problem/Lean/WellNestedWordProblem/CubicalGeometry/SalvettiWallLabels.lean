import WellNestedWordProblem.CubicalGeometry.OrientedSquareWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.LabeledDevelopmentEquiv

/-! Signed labels on halfspaces define a local map into a Salvetti
model if signed directions are unique and commuting corners fill.
Since parallel sides of each square discard the same halfspace,
the Artin labels integrate on the principal wall dual. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A L : Type} [GroupLaw A] {seeds : List (Set A)} {E : L→L→Prop}

structure SalvettiWallLabels (seeds : List (Set A)) (E : L→L→Prop) where
  label : Set A→L
  sign : Set A→Bool
  label_compl : ∀ U∈orbits seeds,label Uᶜ=label U
  sign_compl : ∀ U∈orbits seeds,sign Uᶜ= !sign U
  unique_direction : ∀ {x y z : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val)
    (f : (dualGraph seeds).Adj x.val z.val), label (discardedHalfspace e)=label (discardedHalfspace f) →
    sign (discardedHalfspace e)=sign (discardedHalfspace f) → y=z
  fill_corner : ∀ {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
    (xz : (dualGraph seeds).Adj x.val z.val), E (label (discardedHalfspace xy)) (label (discardedHalfspace xz)) →
    ∃ w : Vertices seeds,(dualGraph seeds).Adj y.val w.val ∧ (dualGraph seeds).Adj z.val w.val ∧ x≠w
  square_commutes : ∀ {x y z w : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
    (xz : (dualGraph seeds).Adj x.val z.val), (dualGraph seeds).Adj y.val w.val →
    (dualGraph seeds).Adj z.val w.val → y≠z → x≠w →
    E (label (discardedHalfspace xy)) (label (discardedHalfspace xz))

variable (P : SalvettiWallLabels seeds E)

def signedLocalEdge (a : L) (s : Bool) (x y : Vertices seeds) : Prop :=
  ∃ e : (dualGraph seeds).Adj x.val y.val,
    P.label (discardedHalfspace e)=a ∧ P.sign (discardedHalfspace e)=s

theorem reverse_signedLocalEdge {a : L} {s : Bool} {x y : Vertices seeds} (e : signedLocalEdge P a s x y) :
    signedLocalEdge P a (!s) y x := by
  obtain ⟨adj,lab,pol⟩ := e
  have mem := x.val.contained (discarded_mem_of_edge adj).1
  refine ⟨adj.symm,?_,?_⟩
  · rwa [discarded_of_reverse adj,P.label_compl _ mem]
  · rw [discarded_of_reverse adj,P.sign_compl _ mem,pol]

private theorem fill_signed_corner (irr : ∀ a,¬E a a) {a b : L} (ab : E a b) {s t : Bool}
    {x y z : Vertices seeds} (e : signedLocalEdge P a s x y) (f : signedLocalEdge P b t x z) :
    ∃ w,signedLocalEdge P b t y w ∧ signedLocalEdge P a s z w := by
  obtain ⟨xy,ell,sgn⟩ := e
  obtain ⟨xz,ell',sgn'⟩ := f
  obtain ⟨w,yw,zw,sep⟩ := P.fill_corner xy xz (ell.symm ▸ (ell'.symm ▸ ab))
  have differ : y≠z := by
    intro eq
    subst z
    have same : a=b := ell.symm.trans ell'
    exact irr a (same ▸ ab)
  have pair := parallel_square_edges_discard_same_halfspace xy yw xz zw differ sep
  exact ⟨w,⟨yw,pair.2 ▸ ell',pair.2 ▸ sgn'⟩,⟨zw,pair.1 ▸ ell,pair.1 ▸ sgn⟩⟩

def localOfWallLabels (irr : ∀ a,¬E a a) : Local E (Vertices seeds) where
  edge a := signedLocalEdge P a true
  injective_edges a := by
    constructor
    · rintro x y z ⟨e,h,s⟩ ⟨e',h',s'⟩
      exact P.unique_direction e e' (h.trans h'.symm) (s.trans s'.symm)
    · intro x y z h h'
      obtain ⟨e,l,s⟩ := reverse_signedLocalEdge P h
      obtain ⟨e',l',s'⟩ := reverse_signedLocalEdge P h'
      exact P.unique_direction e e' (l.trans l'.symm) (s.trans s'.symm)
  corners a b ab := by
    constructor
    · exact fun {_ _ _} e f => fill_signed_corner P irr ab e f
    · intro x y z e f
      obtain ⟨w,v,h⟩ := fill_signed_corner P irr ab (reverse_signedLocalEdge P e) f
      exact ⟨w,v,reverse_signedLocalEdge P h⟩
    · intro x y z e f
      obtain ⟨w,v,h⟩ := fill_signed_corner P irr ab e (reverse_signedLocalEdge P f)
      exact ⟨w,reverse_signedLocalEdge P v,h⟩
    · intro x y z e f
      obtain ⟨w,v,h⟩ := fill_signed_corner P irr ab (reverse_signedLocalEdge P e) (reverse_signedLocalEdge P f)
      exact ⟨w,reverse_signedLocalEdge P v,reverse_signedLocalEdge P h⟩

def salvettiEdgeWeight (x y : Vertices seeds) : Artin E := by
  classical
  exact if e : (dualGraph seeds).Adj x.val y.val then
    letter E (P.label (discardedHalfspace e),P.sign (discardedHalfspace e)) else 1

theorem salvetti_edge_weight_of_adj {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
    salvettiEdgeWeight P x y=letter E (P.label (discardedHalfspace e),P.sign (discardedHalfspace e)) := by
  classical
  simp only [salvettiEdgeWeight,dite_eq_left e]

theorem salvetti_edge_weights_closed : Closed (principalGrading seeds) (salvettiEdgeWeight P) where
  inverse := by
    intro x y e
    change (dualGraph seeds).Adj x.val y.val at e
    have mem := x.val.contained (discarded_mem_of_edge e).1
    rw [salvetti_edge_weight_of_adj P e.symm,salvetti_edge_weight_of_adj P e,discarded_of_reverse e,
      P.label_compl _ mem,P.sign_compl _ mem,signed_inv]
  square := by
    intro x y z w xy yw xz zw distinct diagonal
    obtain ⟨side₁,side₂⟩ := parallel_square_edges_discard_same_halfspace xy yw xz zw distinct diagonal
    rw [salvetti_edge_weight_of_adj P xy,salvetti_edge_weight_of_adj P yw,
      salvetti_edge_weight_of_adj P xz,salvetti_edge_weight_of_adj P zw,←side₁,←side₂]
    have comm := gen_commute (P.square_commutes xy xz yw zw distinct diagonal)
    cases P.sign (discardedHalfspace xy) <;> cases P.sign (discardedHalfspace xz)
    · exact comm.inv_inv.eq
    · exact comm.inv_left.eq
    · exact comm.inv_right.eq
    · exact comm.eq

variable {G : Type} [Group G] [MulAction G (Vertices seeds)]

theorem local_wall_labels_equivariant
    (irr : ∀ a,¬E a a)
    (move : ∀ (g : G) {x y : Vertices seeds},(dualGraph seeds).Adj x.val y.val →
      (dualGraph seeds).Adj (g • x).val (g • y).val)
    (keeps : ∀ (g : G) {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val),
      P.label (discardedHalfspace (move g e))=P.label (discardedHalfspace e) ∧
      P.sign (discardedHalfspace (move g e))=P.sign (discardedHalfspace e)) :
    ∀ a,Equivariant G ((localOfWallLabels P irr).edge a) := by
  rintro a g x y ⟨e,h,s⟩
  exact ⟨move g e,(keeps g e).1.trans h,(keeps g e).2.trans s⟩

theorem development_of_dual_wall_labels [Finite (Canonical.Orbit G (Vertices seeds))]
    (irr : ∀ a,¬E a a)
    (move : ∀ (g : G) {x y : Vertices seeds},(dualGraph seeds).Adj x.val y.val →
      (dualGraph seeds).Adj (g • x).val (g • y).val)
    (keeps : ∀ (g : G) {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val),
      P.label (discardedHalfspace (move g e))=P.label (discardedHalfspace e) ∧
      P.sign (discardedHalfspace (move g e))=P.sign (discardedHalfspace e))
    (free : let base : Vertices seeds := ⟨principal seeds 1,.refl _⟩
      ∀ (g : G),g • base=base → g=1) :
    let origin : Vertices seeds := ⟨principal seeds 1,.refl _⟩
    let Y := quotientLocal (localOfWallLabels P irr) (local_wall_labels_equivariant P irr move keeps)
    ∃ (f : G≃*loops Y (point G origin)) (e : Vertices seeds≃Development.sites Y (point G origin)),
      (∀ g x,(e (g • x)).val=(f g).val*(e x).val) ∧
      (∀ x,Development.proj Y (point G origin) (e x)=point G x) ∧
      ∀ a x y,signedLocalEdge P a true x y ↔ (e y).val=(e x).val*gen E a := by
  let origin : Vertices seeds := ⟨principal seeds 1,.refl _⟩
  refine development_of_equivariant_local_labels (localOfWallLabels P irr) (principalGrading seeds)
    origin ?_ ?_ free move (local_wall_labels_equivariant P irr move keeps)
    (salvettiEdgeWeight P) (salvetti_edge_weights_closed P) ?_ ?_ ?_
  · exact SimpleGraph.dist_self
  · intro x zero
    exact Subtype.ext (x.property.dist_eq_zero_iff.mp zero).symm
  · intro g x y edge
    rw [salvetti_edge_weight_of_adj P (move g edge),salvetti_edge_weight_of_adj P edge,
      (keeps g edge).1,(keeps g edge).2]
  · intro x y edge
    by_cases s : P.sign (discardedHalfspace edge)=true
    · exact ⟨_,.inl ⟨edge,rfl,s⟩⟩
    · have off : P.sign (discardedHalfspace edge)=false := Bool.eq_false_iff.mpr s
      exact ⟨_,.inr (reverse_signedLocalEdge P ⟨edge,rfl,off⟩)⟩
  · rintro a x y ⟨e,h,s⟩
    refine ⟨e,?_⟩
    rw [salvetti_edge_weight_of_adj P e,h,s]
    rfl

theorem finite_special_model_of_dual_wall_labels [Finite L] [Finite (Canonical.Orbit G (Vertices seeds))]
    (symm : ∀ a b,E a b → E b a) (irr : ∀ a,¬E a a)
    (move : ∀ (g : G) {x y : Vertices seeds},(dualGraph seeds).Adj x.val y.val →
      (dualGraph seeds).Adj (g • x).val (g • y).val)
    (keeps : ∀ (g : G) {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val),
      P.label (discardedHalfspace (move g e))=P.label (discardedHalfspace e) ∧
      P.sign (discardedHalfspace (move g e))=P.sign (discardedHalfspace e))
    (free : let base : Vertices seeds := ⟨principal seeds 1,.refl _⟩
      ∀ (g : G),g • base=base → g=1) :
    FiniteSpecialModel G := by
  obtain ⟨f,_,_⟩ := development_of_dual_wall_labels P irr move keeps free
  exact ⟨L,Orbit G (Vertices seeds),inferInstance,inferInstance,E,symm,irr,
    quotientLocal (localOfWallLabels P irr) (local_wall_labels_equivariant P irr move keeps),_,⟨f⟩⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.finite_special_model_of_dual_wall_labels

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.development_of_dual_wall_labels
