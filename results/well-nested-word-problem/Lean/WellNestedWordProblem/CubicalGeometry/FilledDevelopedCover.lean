import WellNestedWordProblem.CubicalGeometry.FilledDevelopedEdgeLifts
import WellNestedWordProblem.CubicalGeometry.FilledCoverTriviality

/-! The union of developed balls is a connected square-compatible
cover. Each directed germ lifts uniquely, and the initial three
sides of any square determine its compatible lifted fourth side. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable (root : FilledOrbitVertex disc K)

local notation "Site" => (DevelopedSite disc K geometry embed root)
local notation "Image" => (developedImage disc K geometry embed root)
local notation "Edge" => (developedEdge disc K geometry embed root)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)

private def follow (e : FilledOrbitGerm disc K) (x : Site) (atSrc : Src e=Image x) : Site :=
  (developed_outgoing_exists disc K geometry embed root x e atSrc).choose

private theorem follows_edge (e : FilledOrbitGerm disc K) (x : Site) (atSrc : Src e=Image x) :
    Edge x e (follow disc K geometry embed root e x atSrc) :=
  (developed_outgoing_exists disc K geometry embed root x e atSrc).choose_spec

private theorem follows_image (e : FilledOrbitGerm disc K) (x : Site) (atSrc : Src e=Image x) :
    Image (follow disc K geometry embed root e x atSrc)=Dst e :=
  developed_edge_target disc K geometry embed root (follows_edge disc K geometry embed root e x atSrc)

private def followEquiv (e : FilledOrbitGerm disc K) : {x : Site // Image x=Src e}≃{x : Site // Image x=Dst e} where
  toFun x :=
    ⟨follow disc K geometry embed root e x.val x.property.symm,follows_image disc K geometry embed root e x.val x.property.symm⟩
  invFun y :=
    let eq := (filled_germ_reverse_source disc K e).trans y.property.symm
    ⟨follow disc K geometry embed root (Rev e) y.val eq,
      (follows_image disc K geometry embed root (Rev e) y.val eq).trans (filled_germ_reverse_target disc K e)⟩
  left_inv := by
    intro x
    apply Subtype.ext
    let y := follow disc K geometry embed root e x.val x.property.symm
    have move := follows_edge disc K geometry embed root e x.val x.property.symm
    have source : Src (Rev e)=Image y := (filled_germ_reverse_source disc K e).trans
      (follows_image disc K geometry embed root e x.val x.property.symm).symm
    change follow disc K geometry embed root (Rev e) y source=x.val
    exact developed_edge_unique_target disc K geometry embed root
      (follows_edge disc K geometry embed root (Rev e) y source)
      (developed_edge_reverses disc K geometry embed root move)
  right_inv := by
    intro y
    let eq := (filled_germ_reverse_source disc K e).trans y.property.symm
    apply Subtype.ext
    have back := developed_edge_reverses disc K geometry embed root (follows_edge disc K geometry embed root (Rev e) y.val eq)
    rw [filled_germ_reverse_reverse] at back
    let x := follow disc K geometry embed root (Rev e) y.val eq
    have source : Src e=Image x := ((follows_image disc K geometry embed root (Rev e) y.val eq).trans
      (filled_germ_reverse_target disc K e)).symm
    change follow disc K geometry embed root e x source=y.val
    exact developed_edge_unique_target disc K geometry embed root (follows_edge disc K geometry embed root e x source) back

def developedFiberTransport : FilledFiberTransport disc K where
  fiber q := {x : Site // Image x=q}
  along := followEquiv disc K geometry embed root

local notation "D" => (developedFiberTransport disc K geometry embed root)

def developedSiteEquiv : Site≃(D).Site where
  toFun x := ⟨Image x,⟨x,rfl⟩⟩
  invFun u := u.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨_,x,rfl⟩; rfl

local notation "AsSite" => (developedSiteEquiv disc K geometry embed root)

private theorem cast_fibre_val {q r : FilledOrbitVertex disc K} (h : q=r)
    (z : {v : Site // Image v=q}) :
    (show {v : Site // Image v=r} from h ▸ z).val=z.val := by
  cases h
  rfl

theorem developed_step_of_edge {x y : Site} {e : FilledOrbitGerm disc K} (step : Edge x e y) :
    (D).step e (AsSite x)=AsSite y := by
  apply (AsSite).symm.injective
  have source := developed_edge_source disc K geometry embed root step
  change ((D).step e (AsSite x)).2.val=y
  rw [FilledFiberTransport.step,dite_eq_left (show (AsSite x).1=Src e from source)]
  let casted : {v : Site // Image v=Src e} := source ▸ (⟨x,rfl⟩ : {v : Site // Image v=Image x})
  change (followEquiv disc K geometry embed root e casted).val=y
  have read : casted=⟨x,source⟩ :=
    Subtype.ext (cast_fibre_val disc K geometry embed root source ⟨x,rfl⟩)
  rw [read]
  exact developed_edge_unique_target disc K geometry embed root (follows_edge disc K geometry embed root e x source.symm) step

theorem developed_fiber_transport_compatible : (D).Compatible where
  inverse := by
    intro e a
    let x : Site := a.val
    have to_ : AsSite x=⟨Src e,a⟩ := by
      apply (AsSite).symm.injective
      rfl
    rw [←to_]
    have src : Src e=Image x := a.property.symm
    obtain ⟨y,xy⟩ := developed_outgoing_exists disc K geometry embed root x e src
    rw [developed_step_of_edge disc K geometry embed root xy,
      developed_step_of_edge disc K geometry embed root (developed_edge_reverses disc K geometry embed root xy)]
  square := by
    intro e f g h sq a
    let x : Site := a.val
    have to_ : AsSite x=⟨Src e,a⟩ := by
      apply (AsSite).symm.injective
      rfl
    rw [←to_]
    have src : Src e=Image x := a.property.symm
    have same := (filled_square_source_tip_agreement disc K sq).1
    obtain ⟨y,xy⟩ := developed_outgoing_exists disc K geometry embed root x e src
    obtain ⟨z,xz⟩ := developed_outgoing_exists disc K geometry embed root x g (same.symm.trans src)
    obtain ⟨w,yw,zw⟩ := developed_square_lifts disc K geometry embed root xy xz sq
    rw [developed_step_of_edge disc K geometry embed root xy,developed_step_of_edge disc K geometry embed root xz,
      developed_step_of_edge disc K geometry embed root yw,developed_step_of_edge disc K geometry embed root zw]

private theorem append_path {x y z : (D).Site} {p q : List (FilledOrbitGerm disc K)}
    (first : (D).Path x y p) (last : (D).Path y z q) : (D).Path x z (p++q) := by
  induction first with
  | nil x => exact last
  | cons e src p ih => exact .cons e src (ih last)

private theorem path_of_lifted_edge {x y : Site} {e : FilledOrbitGerm disc K} (adj : Edge x e y) :
    (D).Path (AsSite x) (AsSite y) [e] := by
  apply FilledFiberTransport.Path.cons e (developed_edge_source disc K geometry embed root adj)
  rw [developed_step_of_edge disc K geometry embed root adj]
  exact .nil _

local notation "Origin" => (birth disc K geometry embed root 0 PUnit.unit)

private theorem paths_between_origin_and (x : Site) :
    (∃ p,(D).Path (AsSite Origin) (AsSite x) p) ∧ (∃ q,(D).Path (AsSite x) (AsSite Origin) q) := by
  have exists_ (n : ℕ) (x : Site) (degree : x.1=n) :
      (∃ p,(D).Path (AsSite Origin) (AsSite x) p) ∧ (∃ q,(D).Path (AsSite x) (AsSite Origin) q) := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases start : n=0
      · have atRoot : x=Origin := by
          obtain ⟨i,u,hu⟩ := x
          have e : i=0 := degree.trans start
          subst i
          have same : u=PUnit.unit := Subsingleton.elim (α:=PUnit) u _
          subst u
          rfl
        rw [atRoot]
        exact ⟨⟨[],.nil _⟩,⟨[],.nil _⟩⟩
      · obtain ⟨y,e,yx,low⟩ := developed_has_parent disc K geometry embed root x (by rwa [degree])
        have ⟨⟨p,go⟩,⟨q,back⟩⟩ := ih y.1 (by omega) y rfl
        have startEdge := path_of_lifted_edge disc K geometry embed root yx
        have endEdge := path_of_lifted_edge disc K geometry embed root (developed_edge_reverses disc K geometry embed root yx)
        exact ⟨⟨p++[e],append_path disc K geometry embed root go startEdge⟩,
          ⟨[Rev e]++q,append_path disc K geometry embed root endEdge back⟩⟩
  exact exists_ x.1 x rfl

theorem developed_fiber_paths (x y : (D).Site) : ∃ p,(D).Path x y p := by
  obtain ⟨u,rfl⟩ := (AsSite).surjective x
  obtain ⟨v,rfl⟩ := (AsSite).surjective y
  obtain ⟨p,back⟩ := (paths_between_origin_and disc K geometry embed root u).2
  obtain ⟨q,go⟩ := (paths_between_origin_and disc K geometry embed root v).1
  exact ⟨p++q,append_path disc K geometry embed root back go⟩

theorem developed_image_injective (loops : CubicalOrbitLoops seeds disc K) : Function.Injective Image := by
  intro x y same
  apply (AsSite).injective
  exact (D).connected_projection_injective loops (developed_fiber_transport_compatible disc K geometry embed root)
    (developed_fiber_paths disc K geometry embed root) same

theorem developed_image_surjective (loops : CubicalOrbitLoops seeds disc K) : Function.Surjective Image := by
  intro q
  have p := (filled_orbit_graph_connected disc K loops root q).some
  have lift {u v : FilledOrbitVertex disc K} (p : (filledOrbitGraph disc K loops).Walk u v) :
      (∃ x,Image x=u) → ∃ x,Image x=v := by
    induction p with
    | nil => exact id
    | cons edge _ ih =>
      rintro ⟨x,rfl⟩
      obtain ⟨e,atSrc,atEnd⟩ := filled_adjacency_has_germ disc K edge
      obtain ⟨y,xy⟩ := developed_outgoing_exists disc K geometry embed root x e atSrc
      exact ih ⟨y,(developed_edge_target disc K geometry embed root xy).trans atEnd⟩
  exact lift p ⟨Origin,rfl⟩

def developedEquiv (loops : CubicalOrbitLoops seeds disc K) : Site≃FilledOrbitVertex disc K :=
  Equiv.ofBijective Image ⟨developed_image_injective disc K geometry embed root loops,
    developed_image_surjective disc K geometry embed root loops⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall.developedEquiv
