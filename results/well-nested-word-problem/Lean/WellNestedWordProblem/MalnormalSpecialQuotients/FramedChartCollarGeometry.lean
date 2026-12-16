import WellNestedWordProblem.MalnormalSpecialQuotients.FramedPrincipalCollars
import WellNestedWordProblem.MalnormalSpecialQuotients.CollarPointOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFrameOrbitRestriction
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedOrbitHullModel

/-! Read the collar overlap, compactness and properness bounds
in an equivariant metric chart of the framed principal dual. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
open WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Q I L V : Type} [GroupLaw G] [Group Q] [Finite Q] [Fintype I] [Fintype L] [Finite V]
local notation "Γ" => (G×Q)
local instance instGroupLawProd_wNMSQTFramedChartCollarGeometry : GroupLaw (G×Q) := WNPlane.projectLaw (G×Q)
variable {seeds : List (Set (G×Q))} (disc : Discrete seeds)
variable {E : L→L→Prop} {X : Local E V} {o : V}
variable (φ : Vertices seeds≃sites X o)
variable [MulAction G (sites X o)]
variable (iso : ∀ x y,(metric X o).d (φ x) (φ y)=(regionDistance (principal seeds 1)).d x y)
variable (chartNat : ∀ (g : G) x,φ ((vertexAction disc).smul ((g,1) : G×Q) x)=g • φ x)
variable (P : I→Subgroup G) (C : FramedPrincipalCollars (Q:=Q) disc P)

include iso chartNat in
omit [Fintype L] [Finite V] in
theorem framed_chart_isometric_action (g : G) (x y : sites X o) :
    (metric X o).d (g • x) (g • y)=(metric X o).d x y := by
  obtain ⟨p,rfl⟩ := φ.surjective x
  obtain ⟨q,rfl⟩ := φ.surjective y
  rw [←chartNat,←chartNat,iso,iso]
  exact framed_principal_slice_isometric (Q:=Q) disc g p q

include chartNat in
omit [Fintype L] [Finite V] in
theorem framed_chart_has_finite_site_orbits (family : LocalFamily seeds) :
    Finite (Orbit G (sites X o)) := by
  classical
  let _ : Group Γ := Electric.Combing.toGroup Γ
  let _ : Monoid Γ := (Electric.Combing.toGroup Γ).toMonoid
  let _ := vertexAction disc
  obtain ⟨F,meets,_⟩ := finite_vertex_and_edge_orbit_pool disc family
  let r (p : F×Q) := point G (φ (((1,p.2) : Γ) • p.1.val))
  apply Finite.of_surjective r
  intro c
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective c
  obtain ⟨y,rfl⟩ := φ.surjective x
  obtain ⟨g,found⟩ := meets y
  let z : F := ⟨g • y,found⟩
  let h : Γ := g⁻¹
  have step : h • z.val=y := inv_smul_smul _ _
  have same : ((h.1,1) : Γ)*(1,h.2)=h := by
    rcases h with ⟨a,b⟩
    exact Prod.ext (mul_one a) (one_mul b)
  have lifted : h.1 • φ (((1,h.2) : Γ) • z.val)=φ y := by
    calc
      _ = φ ((vertexAction disc).smul (h.1,1) (((1,h.2) : Γ) • z.val)) := (chartNat _ _).symm
      _ = φ (((h.1,1) : Γ) • (((1,h.2) : Γ) • z.val)) := rfl
      _ = φ y := by rw [←mul_smul,same,step]
  exact ⟨(z,h.2),(orbit_move h.1 _).symm.trans (congrArg (point G) lifted)⟩

include iso chartNat in
omit [Finite Q] [Fintype L] [Finite V] in
theorem framed_chart_metric_action_proper (family : LocalFamily seeds)
    (stabs : letI : Group (G×Q) := Electric.Combing.toGroup (G×Q)
      letI := vertexAction disc
      ∀ x : Vertices seeds,Finite (MulAction.stabilizer (G×Q) x)) :
    ∀ x r,{g : G | (metric X o).d x (g • x)≤r}.Finite := by
  let _ : Group Γ := Electric.Combing.toGroup Γ
  let _ : Monoid Γ := (Electric.Combing.toGroup Γ).toMonoid
  let _ := vertexAction disc
  intro x R
  obtain ⟨z,rfl⟩ := φ.surjective x
  let f (g : G) : Γ := (g,1)
  have inj : Function.Injective f := fun _ _ eq=>congrArg Prod.fst eq
  refine ((principal_metric_action_proper disc family stabs z R).preimage inj.injOn).subset ?_
  intro g near
  change (regionDistance (principal seeds 1)).d z (((g,1) : Γ) • z)≤R
  rw [←iso]
  have read : φ (((g,1) : Γ) • z)=g • φ z := chartNat g z
  rwa [read]

include chartNat in
omit [Finite Q] [Fintype I] [Fintype L] [Finite V] in
theorem framed_chart_collar_moves (g : G) (c : Coset P) (x : sites X o) :
    g • x∈φ '' C.carrier (g • c) ↔ x∈φ '' C.carrier c := by
  obtain ⟨z,rfl⟩ := φ.surjective x
  have reads {s : Coset P} {u : Vertices seeds} : φ u∈φ '' C.carrier s ↔ u∈C.carrier s := by
    constructor
    · rintro ⟨p,hp,read⟩
      exact φ.injective read ▸ hp
    · exact fun h=>⟨u,h,rfl⟩
  rw [←chartNat,reads,reads]
  exact C.moves g c z

include iso in
omit [Finite V] in
theorem framed_chart_collar_point_orbits_finite :
    letI := collarPointAction (G:=G) (fun g i x h=>
      (framed_chart_collar_moves disc φ chartNat P C g i x).mpr h)
    Finite (Orbit G (CollarPoints (fun c=>φ '' C.carrier c))) := by
  let _ : MulAction G I :=
    { smul := fun _ i=>i, one_smul := fun _=>rfl, mul_smul := fun _ _ _=>rfl }
  refine MalnormalSpecialQuotients.finite_collar_point_orbits_from_base_centers (G:=G) (I:=I) (V:=sites X o) P
    (fun c=>φ '' C.carrier c) (fun g i x h=>(framed_chart_collar_moves disc φ chartNat P C g i x).mpr h)
    (metric X o) (framed_chart_isometric_action disc φ iso chartNat) (WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_metric_proper X o)
    (fun _ (q : Q)=>φ (groupSite disc ((1,q) : Γ))) ?_
  intro i
  obtain ⟨R,approx⟩ := C.near i
  refine ⟨R,?_⟩
  rintro _ ⟨x,inC,rfl⟩
  obtain ⟨g,h,q,read⟩ := approx x inC
  refine ⟨g,h,q,?_⟩
  rw [←chartNat,iso]
  exact read

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.framed_chart_collar_point_orbits_finite
