import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionTrackGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedIntrinsicCompletionCovers

/-! Canonical retraction extends side values on the embedded
development. The extended value is constant along all edges
avoiding a single convex component of the inverse image. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.SquarePaths
noncomputable section

variable {L V : Type} [Finite V] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (o : V) (ir : ∀ a, ¬E a a)
variable (T : Set (Artin E)) (cvT : ArtinHull.Convex T)

abbrev embeddedTrackPoint (q : ↥(sites X o∩T)) : TrackPreimage X (o,1) T :=
  ⟨q.val,by
    change developedRetraction X o q.val∈T
    rw [developed_retraction_fixes_original_sites X o q.property.1]
    exact q.property.2⟩

theorem embedded_carrier_in_track_component (q : ↥(sites X o∩T)) :
    sites X o∩T⊆trackComponent X (o,1) T ir cvT (embeddedTrackPoint X o T q) := by
  let S := sites X o∩T
  have convex : ArtinHull.Convex S := by
    rintro x ⟨x₀,x₁⟩ y ⟨y₀,y₁⟩ z interval
    exact ⟨metric_convex X o x₀ y₀ interval,cvT _ x₁ _ y₁ _ interval⟩
  intro g hg
  let u : S := ⟨g,hg⟩
  let f := embeddedTrackPoint X o T
  obtain ⟨w,route⟩ := ArtinHull.connected S convex ir q u
  let P := ArtinHull.local_ S convex ir
  let Z := trackPreimageLocal X (o,1) T ir cvT
  refine ⟨f u,rfl,Artin.reindex id (fun _ _ => id) w,?_⟩
  exact reindexed_local_path P Z id (fun _ _ => id) f (fun a u v e => e) route

private def chargeChart {A : Type} [Group A] (T : Set (Artin E)) (side : Artin E→A) (x : Artin E) : A :=
  open Classical in if x∈T then 1 else side x

omit [Fintype L] in
private theorem charge_chart_edge {A : Type} [Group A] (S T : Set (Artin E)) (P Q : S→Prop)
    (side : Artin E→A) {x y : S} (atX : P x ↔ x.val∈T) (atY : P y ↔ y.val∈T)
    (markedX : Q x ↔ x.val∈T) (markedY : Q y ↔ y.val∈T)
    (same : x.val∉T → y.val∉T → side x.val=side y.val) :
    cutCharge P Q (fun v => side v.val) x y =
      (chargeChart T side x.val)⁻¹*chargeChart T side y.val := by
  classical
  by_cases h : x.val∈T <;> by_cases k : y.val∈T
  · simp [cutCharge,chargeChart,h,k,atX.mpr h,atY.mpr k]
  · simp [cutCharge,chargeChart,h,k,markedX.mpr h,mt atY.mp k]
  · simp [cutCharge,chargeChart,h,k,markedY.mpr k,mt atX.mp h,mt markedX.mp h]
  · simp [cutCharge,chargeChart,h,k,mt markedX.mp h,mt markedY.mp k,same h k]

theorem canonical_retraction_extends_cut {A : Type} [Group A]
    (symm : ∀ a b, E a b → E b a)
    (D : Set (Artin E)) (M : ℕ)
    (bounded : ∀ {x y : Artin E}, Step E x y → dist E (developedRetraction X o x) (developedRetraction X o y)≤M)
    (thick : ∀ u∈sites X o, ∀ v∈D, dist E u v≤M → u∈T)
    (side : Artin E→A)
    (constant : ∀ {x y : Artin E}, Step E x y → x∈sites X o → y∈sites X o →
      x∉D → y∉D → side x=side y)
    (S : Set (Artin E)) (cvS : ArtinHull.Convex S) (includes : sites X o⊆S)
    (q : ↥(sites X o∩T)) :
    let C := trackComponent X (o,1) T ir cvT (embeddedTrackPoint X o T q)
    let read := cutCharge (fun v : S => landsIn X (o,1) T v.val)
      (fun v => v.val∈C) (fun v => side (developedRetraction X o v.val))
    ∃ extended : S→A,
      (∀ x : S, x.val∈sites X o → x.val∉T → extended x=side x.val) ∧
      (∀ x y : S, Step E x.val y.val → x.val∉C → y.val∉C → extended x=extended y) ∧
      (∀ x : S, x.val∈C → extended x=1) ∧
      ∀ x y : S, Step E x.val y.val → extended y=extended x*read x y := by
  let r : TrackPreimage X (o,1) T := embeddedTrackPoint X o T q
  let C := trackComponent X (o,1) T ir cvT r
  let B := ArtinHull.convexGrading S cvS ⟨q.val,includes q.property.1⟩
  let inside (v : S) := landsIn X (o,1) T v.val
  let marked (v : S) := v.val∈C
  let directions (v : S) := side (developedRetraction X o v.val)
  let read := cutCharge inside marked directions
  let value := potential B read
  let anchor : S := ⟨q.val,includes q.property.1⟩
  have same {x y : S} (e : Step E x.val y.val) (outside : ¬inside x) :
      directions x=directions y :=
    track_side_is_constant_outside_thickening X o D T M bounded thick side constant e outside
  have closed : Closed B read :=
    completion_component_cut_charge X (o,1) T ir cvT symm r S cvS anchor directions (fun e h _ => same e h)
  let normalized (v : S) := (value anchor)⁻¹*value v
  have stepValue {x y : S} (e : Step E x.val y.val) : normalized y=normalized x*read x y := by
    change (value anchor)⁻¹*value y=(value anchor)⁻¹*value x*read x y
    rw [mul_assoc]
    exact congrArg ((value anchor)⁻¹*·) (integrate B read closed e).symm
  refine ⟨normalized,?_,?_,?_,fun _ _ => stepValue⟩
  · intro v inSites outside
    let R := sites X o
    let cvR : ArtinHull.Convex R := fun _ hx _ hy _ along => metric_convex X o hx hy along
    let X' := ArtinHull.local_ R cvR ir
    let f (u : R) : S := ⟨u.val,includes u.property⟩
    let q' : R := ⟨q.val,q.property.1⟩
    have fixed (u : R) : developedRetraction X o u.val=u.val :=
      developed_retraction_fixes_original_sites X o u.property
    have before (u : R) : inside (f u) ↔ u.val∈T := by
      change developedRetraction X o u.val∈T ↔ u.val∈T
      rw [fixed]
    have position (u : R) : marked (f u) ↔ u.val∈T := by
      constructor
      · rintro ⟨z,eq,_,_⟩
        apply (before u).mp
        change landsIn X (o,1) T u.val
        change z.val=u.val at eq
        rw [←eq]
        exact z.property
      · intro mem
        exact embedded_carrier_in_track_component X o ir T cvT q ⟨u.property,mem⟩
    let chart (u : R) := chargeChart T side u.val
    have across {x y : R} (e : Step E x.val y.val) : value (f y)=value (f x)*((chart x)⁻¹*chart y) := by
      have eq := (integrate B read closed (show B.edge (f x) (f y) from e)).symm
      change value (f y)=value (f x)*read (f x) (f y) at eq
      have localSide (u : R) : directions (f u)=side u.val := congrArg side (fixed u)
      have dir : read (f x) (f y)=cutCharge inside marked (fun v : S => side v.val) (f x) (f y) := by
        classical
        unfold read cutCharge
        rw [localSide x,localSide y]
      have agree (hx : x.val∉T) (_ : y.val∉T) : side x.val=side y.val :=
        (localSide x).symm.trans ((same e (mt (before x).mp hx)).trans (localSide y))
      rw [dir,charge_chart_edge S T inside marked side (before x) (before y) (position x) (position y) agree] at eq
      exact eq
    have start : chart q'=1 := by simp [chart,chargeChart,q',q.property.2]
    have readPath {u : R} {g : Artin E} (route : Path X' q' g u) :
        value (f u)=value anchor*chart u := by
      induction route with
      | nil => rw [start,mul_one]
      | plus a _ edge ih =>
        rw [across (⟨(a,true),edge⟩ : Step E _ _),ih,mul_assoc,mul_inv_cancel_left]
      | minus a _ edge ih =>
        rw [across (step_symm E (⟨(a,true),edge⟩ : Step E _ _)),ih,mul_assoc,mul_inv_cancel_left]
    let v' : R := ⟨v.val,inSites⟩
    obtain ⟨g,route⟩ := ArtinHull.connected R cvR ir q' v'
    have e : value v=value anchor*chargeChart T side v.val := readPath route
    change (value anchor)⁻¹*value v=side v.val
    rw [e,inv_mul_cancel_left]
    simp [chargeChart,outside]
  · intro x y e noX noY
    exact congrArg ((value anchor)⁻¹*·) (cut_potential_avoiding B closed e noX noY)
  · intro v hv
    let R := S∩C
    have cvR : ArtinHull.Convex R := by
      rintro a ⟨aS,aC⟩ b ⟨bS,bC⟩ x along
      exact ⟨cvS _ aS _ bS _ along,track_component_convex X (o,1) T ir cvT r _ aC _ bC _ along⟩
    let Z := ArtinHull.local_ R cvR ir
    have startC : q.val∈C := ⟨r,rfl,1,.nil r⟩
    let q₀ : R := ⟨q.val,anchor.property,startC⟩
    let f (x : R) : S := ⟨x.val,x.property.1⟩
    have sits (x : R) : inside (f x) := by
      obtain ⟨z,readZ,_,_⟩ := x.property.2
      change z.val=x.val at readZ
      change landsIn X (o,1) T x.val
      exact readZ ▸ z.property
    have inner {x y : R} (e : Step E x.val y.val) : normalized (f y)=normalized (f x) := by
      rw [stepValue (x:=f x) (y:=f y) e]
      change normalized (f x)*cutCharge inside marked directions (f x) (f y)=normalized (f x)
      classical
      simp [cutCharge,sits x,sits y]
    have routeId {x : R} {g : Artin E} (p : Path Z q₀ g x) : normalized (f x)=1 := by
      induction p with
      | nil => exact inv_mul_cancel _
      | plus a _ e ih => exact (inner ⟨(a,true),e⟩).trans ih
      | minus a _ e ih => exact (inner (step_symm E ⟨(a,true),e⟩)).trans ih
    let v₀ : R := ⟨v.val,v.property,hv⟩
    obtain ⟨g,route⟩ := ArtinHull.connected R cvR ir q₀ v₀
    exact routeId route

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.canonical_retraction_extends_cut
