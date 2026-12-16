import WellNestedWordProblem.MalnormalSpecialQuotients.BasedIntersectionCover
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleProductSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexHull
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexLocalModel

/-! Based intersection control in the actual Artin development.
Cocompact convex carriers supply finite orbit banks, and a compact
special model supplies separability of the relevant double cosets. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V T : Type} [GroupLaw G] [Finite L]
variable {E : L→L→Prop} (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T→G}

@[instance_reducible] def markedDeckAction : MulAction G (sites X o) :=
  letI := Development.deck X o
  MulAction.compHom (sites X o) e.toMonoidHom

omit [Finite L] in
theorem marked_deck_transport_injective (w : sites X o) (g h : G) :
    letI := markedDeckAction X o e
    g • w=h • w → g=h := by
  let _ := markedDeckAction X o e
  intro eq
  apply e.injective
  apply Subtype.ext
  exact mul_right_cancel (congrArg (fun x : sites X o => x.val) eq)

theorem orbit_bank_of_bounded_carrier (A : Set (sites X o)) (r : sites X o) (R : ℕ) :
    letI := markedDeckAction X o e
    (∀ x∈A, ∃ h ∈ MulAction.stabilizer G A, (metric X o).d x (h • r)≤R) →
      ∃ (I : Type) (_ : Finite I) (u : I→sites X o), orbitBank (MulAction.stabilizer G A) u=A := by
  let _ := markedDeckAction X o e
  let _ : Fintype L := Fintype.ofFinite _
  intro near
  let D := metric X o
  let S : Set (sites X o) := {x | x∈A ∧ D.d r x≤R}
  have finite : S.Finite := (ball_finite X o r R).subset (fun _ hx => hx.2)
  refine ⟨S,finite.to_subtype,Subtype.val,?_⟩
  ext x
  constructor
  · rintro ⟨u,g,rfl⟩
    have eq : g.val • A=A := g.property
    have member : g.val • u.val ∈ g.val • A := Set.smul_mem_smul_set u.property.1
    exact (congrArg (fun B : Set (sites X o) => g.val • u.val∈B) eq).mp member
  · intro hx
    obtain ⟨h,hh,close⟩ := near x hx
    let y : sites X o := h⁻¹ • x
    have keep : h⁻¹ • A=A := (MulAction.stabilizer G A).inv_mem hh
    have member : y∈A := keep ▸ Set.smul_mem_smul_set hx
    have diff : D.d r y≤R := by
      have ds := ArtinHull.translate_dist (e h).val r.val y.val
      change D.d (h • r) (h • y)=D.d r y at ds
      rw [show h • y=x from smul_inv_smul _ _,D.symm (h • r) x] at ds
      exact ds ▸ close
    exact ⟨⟨y,member,diff⟩,⟨h,hh⟩,smul_inv_smul _ _⟩

def developedGraph : SimpleGraph (sites X o) where
  Adj x y := (metric X o).d x y=1
  symm := ⟨fun x y h => ((metric X o).symm y x).trans h⟩
  loopless := ⟨fun x h => Nat.zero_ne_one (((metric X o).refl x).symm.trans h)⟩

omit [Finite L] in
theorem convex_developed_graph_connected (A : Set (sites X o)) (convex : Convex (metric X o) A) :
    ((developedGraph X o).induce A).Preconnected := by
  intro a b
  let D := metric X o
  have make (d : ℕ) (a : A) (dist : D.d a.val b.val=d) :
      ((developedGraph X o).induce A).Reachable a b := by
    induction d generalizing a with
    | zero =>
      obtain eq : a=b := Subtype.ext (metric_sep X a.val b.val dist)
      exact eq.symm ▸ SimpleGraph.Reachable.refl b
    | succ d ih =>
      obtain ⟨x,step,rest⟩ := at_distance X o a.val b.val 1 (by rw [dist]; omega)
      have inA : x∈A := convex a.val a.property b.val b.property x rest
      have first : ((developedGraph X o).induce A).Adj a ⟨x,inA⟩ := step
      have finish : D.d x b.val=d := by
        change D.d a.val x=1 at step
        change D.d a.val x+D.d x b.val=D.d a.val b.val at rest
        omega
      exact first.reachable.trans (ih ⟨x,inA⟩ finish)
  exact make (D.d a.val b.val) a rfl

/-- Based convex carriers in a compact special group have a finite
cover in which their images intersect along the projected physical
intersection and therefore have connected intersection. -/
theorem special_cover_of_connected_carrier_intersection
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (model : FiniteSpecialModel G) (A B : Set (sites X o))
    (convA : Convex (metric X o) A) (convB : Convex (metric X o) B)
    (a b : sites X o) (RA RB QA QB : ℕ) :
    letI := markedDeckAction X o e
    (∀ x∈A, ∃ h ∈ MulAction.stabilizer G A, (metric X o).d x (h • a)≤RA) →
    (∀ x∈B, ∃ h ∈ MulAction.stabilizer G B, (metric X o).d x (h • b)≤RB) →
    IsQuasiconvex m (MulAction.stabilizer G A) QA →
    IsQuasiconvex m (MulAction.stabilizer G B) QB →
    ∃ K : Subgroup G, K.FiniteIndex ∧ MulAction.stabilizer G A≤K ∧
      letI := MulAction.compHom (sites X o) K.subtype
      let z := TreeFilling.vertex (V := sites X o) K
      ((SimpleGraph.map z (developedGraph X o)).induce (z '' A ∩ z '' B)).Preconnected := by
  let _ := markedDeckAction X o e
  intro nearA nearB qcA qcB
  obtain ⟨I,finiteI,u,readA⟩ := orbit_bank_of_bounded_carrier X o e A a RA nearA
  obtain ⟨J,finiteJ,v,readB⟩ := orbit_bank_of_bounded_carrier X o e B b RB nearB
  let _ : Finite I := finiteI
  let _ : Finite J := finiteJ
  let P := MulAction.stabilizer G A
  let Q := MulAction.stabilizer G B
  have joined : ((developedGraph X o).induce (orbitBank P u ∩ orbitBank Q v)).Preconnected := by
    rw [show orbitBank P u=A from readA,show orbitBank Q v=B from readB]
    exact convex_developed_graph_connected X o (A∩B) (fun x hx y hy z between =>
      ⟨convA x hx.1 y hy.1 z between,convB x hx.2 y hy.2 z between⟩)
  have sep := double_product_separable m C hyp
    (fun S R qs => (quasiconvex_special_subgroup m model C R hyp S qs).2) P Q qcA qcB
  obtain ⟨K,index,inside,connects⟩ := finite_cover_for_connected_based_intersection
    (marked_deck_transport_injective X o e) P Q u v (developedGraph X o) joined sep
  refine ⟨K,index,inside,?_⟩
  let _ := MulAction.compHom (sites X o) K.subtype
  let z := TreeFilling.vertex (V := sites X o) K
  change ((SimpleGraph.map z (developedGraph X o)).induce (z '' A ∩ z '' B)).Preconnected
  change ((SimpleGraph.map z (developedGraph X o)).induce
    (z '' orbitBank P u ∩ z '' orbitBank Q v)).Preconnected at connects
  rwa [show orbitBank P u=A from readA,show orbitBank Q v=B from readB] at connects

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.special_cover_of_connected_carrier_intersection
