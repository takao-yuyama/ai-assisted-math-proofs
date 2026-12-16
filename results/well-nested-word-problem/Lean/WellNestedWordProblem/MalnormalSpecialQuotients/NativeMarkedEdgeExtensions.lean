import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierPullbackCuts
import WellNestedWordProblem.MalnormalSpecialQuotients.NativeExactWallExtension
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedOrbitHullModel

/-! A marked cut on the edge group is read in either native
edge development. The exact extension then keeps its signs
on the whole marked edge-group orbit. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls WellNestedWordProblem.CubicalGeometry.SquarePaths
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L U V T : Type} [GroupLaw G] [Fintype L] [Finite U] [Finite V]
variable {E : L→L→Prop} {ev : T→G}
variable (X : Local E U) (Y : Local E V) (o : U) (p : V) (e : G≃*loops X o)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTNativeMarkedEdgeExtensions : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoops_wNMSQTNativeMarkedEdgeExtensions : MulAction (loops Y p) (Artin E) where
  smul h x := h.val*x
  one_smul x := one_mul x
  mul_smul g h x := mul_assoc g.val h.val x

theorem marked_native_carrier_coordinates (m : Marking ev) :
    letI := markedDeckAction X o e
    Nonempty (CarrierOrbitCoordinates (wordDistance m) (metric X o) (baseSite X o)) := by
  let _ := markedDeckAction X o e
  let f : Orbit G (sites X o) → U := Quotient.lift (proj X o) (by
    intro x y rel
    obtain ⟨g,move⟩ := rel
    exact (Development.deck_fibers X o x y).mpr ⟨e g,move⟩)
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨v,rfl⟩ := Quotient.mk_surjective y
    have same : proj X o u=proj X o v := eq
    obtain ⟨h,move⟩ := (Development.deck_fibers X o u v).mp same
    have hit : e.symm h • v=u := by
      change e (e.symm h) • v=u
      rwa [e.apply_symm_apply]
    exact Quotient.sound ⟨e.symm h,hit⟩
  let _ : Finite (Orbit G (sites X o)) := Finite.of_injective f inj
  have injective : Function.Injective (fun g : G=>g • baseSite X o) :=
    fun x y same=>marked_deck_transport_injective X o e _ x y same
  have proper (r : ℕ) : {g : G | (metric X o).d (baseSite X o) (g • baseSite X o)≤r}.Finite :=
    (ball_finite X o (baseSite X o) r).preimage injective.injOn
  exact carrier_orbit_coordinates_exist (wordDistance m) (metric X o) _
    (fun g x fixed=>marked_deck_transport_injective X o e x g 1 (fixed.trans (one_smul _ _).symm))
    (marked_deck_isometric X o e) (MullerSchupp.CenterGeometry.dist_translate m.norm) proper

set_option maxHeartbeats 1450000 in
theorem marked_edge_cut_extends_to_native_development
    (ir : ∀ a, ¬E a a) (symm : ∀ a b,E a b → E b a)
    (incl : sites X o⊆sites Y p) (inclLoop : loops X o≤loops Y p)
    (K : Subgroup G) (m : Marking ev) (C Q r : ℕ)
    (hyper : Rips.FourPoint (wordDistance m) C) (qc : IsQuasiconvex m K Q)
    (side : G→Bool)
    (constant : ∀ x y,(wordDistance m).d x y≤1 →
      ¬WellNestedWordProblem.Geometry.Walls.NearSet (wordDistance m) r x (K : Set G) →
      ¬WellNestedWordProblem.Geometry.Walls.NearSet (wordDistance m) r y (K : Set G) → side x=side y)
    (stable : ∀ g∈K,∀ x,side (g*x)=side x) :
    ∃ (S : Set (Artin E)) (H : Subgroup (loops Y p)) (cut : sites Y p→Bool),
      1∈S ∧ S⊆sites Y p ∧ ArtinHull.Convex S ∧ HasOrbitBank H S ∧
      (∀ g : G,cut ⟨(orbitPoint X o e g).val,incl (orbitPoint X o e g).property⟩=side g) ∧
      (∀ x y : sites Y p,Step E x.val y.val → x.val∉S → y.val∉S → cut x=cut y) ∧
      (∀ k∈H,∀ x y : sites Y p,y.val=k.val*x.val → cut y=cut x) ∧
      H.comap ((Subgroup.inclusion inclLoop).comp e.toMonoidHom)=K := by
  classical
  let _ := markedDeckAction X o e
  let φ := inclusion X o e
  let A := K.map φ
  let D := metric X o
  have inc : A≤loops X o := by
    rintro _ ⟨g,hg,rfl⟩
    exact (e g).property
  obtain ⟨J,hyp,orbitQC⟩ := marked_orbits X o e m C hyper
  obtain ⟨B,convex⟩ := orbitQC K Q qc
  obtain ⟨L,lip⟩ := orbit_lip X o e m
  obtain ⟨coords⟩ := marked_native_carrier_coordinates X o e m
  let support := pulledCarrierSupport coords K r
  let inside : Set (Artin E) := Subtype.val '' support
  let sign (x : Artin E) := if h : x∈sites X o then pulledCarrierCut coords side ⟨x,h⟩ else false
  have readSign (x : sites X o) : sign x.val=pulledCarrierCut coords side x := dite_eq_left x.property
  have root (g : G) : g • baseSite X o=orbitPoint X o e g := Subtype.ext (mul_one (e g).val)
  have near : ∀ x∈inside,∃ h∈A,dist E x h≤coords.offset+L*(r+coords.stepBound) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨k,hk,read⟩ := hx
    refine ⟨φ k,⟨k,hk,rfl⟩,?_⟩
    have first := coords.close x
    rw [root] at first
    have second := (lip (coords.read x) k).trans (Nat.mul_le_mul_left L read)
    exact (D.triangle x (orbitPoint X o e (coords.read x)) (orbitPoint X o e k)).trans
      (Nat.add_le_add first second)
  have out {x y : Artin E} (edge : Step E x y) (hx : x∈sites X o) (hy : y∈sites X o)
      (nx : x∉inside) (_ : y∉inside) : sign x=sign y := by
    let a : sites X o := ⟨x,hx⟩
    let b : sites X o := ⟨y,hy⟩
    have dist : D.d a b≤1 := (step_one E edge).le
    have away : a∉support := fun h=>nx ⟨a,h,rfl⟩
    exact (readSign a).trans ((pulled_carrier_cut_constant_away_from_support coords
      (OrdinaryHyperbolicity.geodesic m) K r side constant dist away).trans (readSign b).symm)
  have keep : ∀ g∈A,∀ x∈sites X o,sign (g*x)=sign x := by
    rintro _ ⟨h,belongs,rfl⟩ x hx
    let a : sites X o := ⟨x,hx⟩
    exact (readSign (h • a)).trans ((pulled_carrier_cut_invariant coords K side stable h belongs a).trans (readSign a).symm)
  obtain ⟨S,H,cut,base,stays,conv,bank,reads,avoids,move,trace⟩ :=
    native_development_extends_edge_cut_exactly X Y o p ir symm incl inclLoop A inc J B
      (coords.offset+L*(r+coords.stepBound)) hyp convex inside near sign out keep
  refine ⟨S,H,cut,base,stays,conv,bank,?_,avoids,move,?_⟩
  · intro g
    let q := orbitPoint X o e g
    exact (reads _ q.property).trans ((readSign q).trans
      (by
        change pulledCarrierCut coords side (orbitPoint X o e g)=side g
        rw [←root]
        exact pulled_carrier_cut_at_base_orbit coords side g))
  · ext g
    have eq := SetLike.ext_iff.mp trace (e g)
    change (Subgroup.inclusion inclLoop (e g)∈H ↔ g∈K)
    apply eq.trans
    change φ g∈K.map φ ↔ g∈K
    constructor
    · rintro ⟨h,member,same⟩
      exact (Subtype.val_injective.comp e.injective) same ▸ member
    · exact fun h=>⟨g,h,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.marked_edge_cut_extends_to_native_development
