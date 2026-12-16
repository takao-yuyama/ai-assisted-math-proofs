import WellNestedWordProblem.MalnormalSpecialQuotients.ContactVoltageTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.ContactChartMetric
import WellNestedWordProblem.MalnormalSpecialQuotients.IsometricBankEdgeTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTurnBankRecognition

/-! On a wide contact chart, the actual isometric action on
occupied banks preserves equality of the finite wall labels. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A R : Type} [GroupLaw A] [Group R] [Finite R] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNMSQTContactVoltageBankAction : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
variable {N : Subgroup A} [N.Normal] [N.FiniteIndex] {disc : Discrete seeds}
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNMSQTContactVoltageBankAction : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N
local notation "Cross" => (finiteCrossingLabels (point N (V:=OrientedWalls seeds)) (oppositeWallOrbit N (seeds:=seeds)))
local notation "Label" => (WallOrbitAlphabet (seeds:=seeds) N)
local notation "Perm" => (ambientWallAlphabetPerm (seeds:=seeds) N)
local notation "Pos" => (ambientWallLabelPositive (seeds:=seeds) N)
local instance instFintypeWallOrbitAlphabet_wNMSQTContactVoltageBankAction : Fintype Label := Fintype.ofFinite _

variable (K : ContactArtinChart N disc)
variable (ρ : Artin (finiteCrossingLabels (point N (V:=OrientedWalls seeds))
  (oppositeWallOrbit N (seeds:=seeds))) →* R)
local instance instFiniteV_wNMSQTContactVoltageBankAction : Finite K.V := K.finite
local notation "π" => (ambientArtinVoltage N disc K.noSwap ρ)
local notation "Y" => (finiteCover K.model π)
local notation "o" => ((K.origin,1))
local notation "chart" => (K.refinedChart ρ)
local notation "Mv" => (translatePrincipalSite disc)

@[instance_reducible] def ContactArtinChart.refinedSiteAction : MulAction A (sites Y o) where
  smul g u := chart (Mv g ((chart).symm u))
  one_smul u := by
    letI := vertexAction disc
    change chart ((1 : A) • (chart).symm u)=u
    rw [one_smul,Equiv.apply_symm_apply]
  mul_smul g h u := by
    letI := vertexAction disc
    change chart ((g*h) • (chart).symm u)=chart (g • (chart).symm (chart (h • (chart).symm u)))
    rw [mul_smul,Equiv.symm_apply_apply]

theorem ContactArtinChart.refined_chart_isometric (x y : Vertices seeds) :
    (metric Y o).d (chart x) (chart y)=(regionDistance (principal seeds 1)).d x y := K.isometric x y

theorem ContactArtinChart.refined_site_action_isometric (g : A) (x y : sites Y o) :
    letI := K.refinedSiteAction ρ
    (metric Y o).d (g • x) (g • y)=(metric Y o).d x y := by
  letI := K.refinedSiteAction ρ
  obtain ⟨u,rfl⟩ := (chart).surjective x
  obtain ⟨v,rfl⟩ := (chart).surjective y
  change (metric Y o).d (chart (Mv g ((chart).symm (chart u)))) (chart (Mv g ((chart).symm (chart v))))=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,K.refined_chart_isometric,
    K.refined_chart_isometric]
  exact translated_distance g (u.property.symm.trans v.property)

local notation "SiteAct" => (K.refinedSiteAction ρ)
local notation "Bank" => (OccupiedArtinBank Y o)

private theorem wall_eq_from_endpoint_eq {a : Label} {p q x y : K.V×((A⧸N)→R)}
    (e : (Y).edge a p q) (f : (Y).edge a x y) (left : p=x) (right : q=y) :
    wall Y a e=wall Y a f := by
  subst x
  subst y
  rfl

private theorem crossed_read_of_negative {L V : Type} {E : L→L→Prop}
    (X : Local E V) (a : L) (s : Bool) (bit : s=false) {p q : V}
    (e : step X s a p q) (f : X.edge a q p) :
    crossed X s a p q e=wall X a f := by
  subst s
  rfl

private theorem crossed_read_of_positive {L V : Type} {E : L→L→Prop}
    (X : Local E V) (a : L) (s : Bool) (bit : s=true) {p q : V}
    (e : step X s a p q) (f : X.edge a p q) :
    crossed X s a p q e=wall X a f := by
  subst s
  rfl

theorem ContactArtinChart.translate_positive_refined_edge {a : Label} (g : A)
    (d : DevelopedEdge Y o a) :
    letI := SiteAct
    let s := Pos g a
    ∃ u : DevelopedEdge Y o (Perm g a),
      u.bankEndpoint s=g • d.initial ∧ u.bankEndpoint (!s)=g • d.terminal ∧
      wall Y (Perm g a) u.projects=K.moveFiniteWall ρ g (wall Y a d.projects) := by
  letI := SiteAct
  let x := (chart).symm d.initial
  let y := (chart).symm d.terminal
  have atX : chart x=d.initial := Equiv.apply_symm_apply _ _
  have atY : chart y=d.terminal := Equiv.apply_symm_apply _ _
  have q : (K.chart y).val=(K.chart x).val*gen Cross a := by
    change (chart y).val=(chart x).val*gen Cross a
    rw [atX,atY,d.advance]
  have e : (Y).edge a (proj Y o (chart x)) (proj Y o (chart y)) := atX.symm ▸ atY.symm ▸ d.projects
  obtain ⟨m,h⟩ := K.move_finite_wall_on_projected_edge ρ g a e
  have original : wall Y a e=wall Y a d.projects :=
    wall_eq_from_endpoint_eq K ρ e d.projects (congrArg (proj Y o) atX) (congrArg (proj Y o) atY)
  rw [original] at h
  have aX : chart (Mv g x)=g • d.initial := rfl
  have aY : chart (Mv g y)=g • d.terminal := rfl
  have coord := K.move_coordinate_step g a q
  cases bit : Pos g a
  · have back : (chart (Mv g x)).val=(chart (Mv g y)).val*gen Cross (Perm g a) := by
      change (chart (Mv g y)).val=(chart (Mv g x)).val*letter Cross (Perm g a,Pos g a) at coord
      rw [bit] at coord
      change (chart (Mv g y)).val=(chart (Mv g x)).val*(gen Cross (Perm g a))⁻¹ at coord
      rw [coord,inv_mul_cancel_right]
    obtain ⟨u,uY,uX⟩ := developed_edge_of_artin_advance _ _ back
    refine ⟨u,uX.trans aX,uY.trans aY,?_⟩
    have h' : K.moveFiniteWall ρ g (wall Y a d.projects)=
        wall Y (Perm g a) (x:=proj Y o (chart (Mv g y))) (y:=proj Y o (chart (Mv g x))) (by
          simpa [step,bit] using m) := by
      exact h.trans (crossed_read_of_negative Y _ _ bit m _)
    rw [h']
    exact wall_eq_from_endpoint_eq K ρ _ _ (congrArg (proj Y o) uY) (congrArg (proj Y o) uX)
  · have ahead : (chart (Mv g y)).val=(chart (Mv g x)).val*gen Cross (Perm g a) := by
      change (chart (Mv g y)).val=(chart (Mv g x)).val*letter Cross (Perm g a,Pos g a) at coord
      rw [bit] at coord
      exact coord
    obtain ⟨u,uX,uY⟩ := developed_edge_of_artin_advance _ _ ahead
    refine ⟨u,uX.trans aX,uY.trans aY,?_⟩
    have h' : K.moveFiniteWall ρ g (wall Y a d.projects)=
        wall Y (Perm g a) (x:=proj Y o (chart (Mv g x))) (y:=proj Y o (chart (Mv g y))) (by
          simpa [step,bit] using m) := by
      exact h.trans (crossed_read_of_positive Y _ _ bit m _)
    rw [h']
    exact wall_eq_from_endpoint_eq K ρ _ _ (congrArg (proj Y o) uX) (congrArg (proj Y o) uY)

theorem ContactArtinChart.occupied_bank_label_natural (g : A) (b : Bank) :
    letI := SiteAct
    letI := occupiedArtinBankAction K.ir (K.refined_site_action_isometric ρ)
    occupiedBankLabel (g • b)=(Perm g b.1,K.moveFiniteWall ρ g (occupiedBankLabel b).2) := by
  letI := SiteAct
  letI := occupiedArtinBankAction K.ir (K.refined_site_action_isometric ρ)
  let d := b.2.representative
  let s := b.2.2
  have present : (⟨b.1,d.nativeBank s⟩ : Bank)=b :=
    Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext b.2.representative_coset) rfl))
  obtain ⟨u,h₁,h₂,h⟩ := K.translate_positive_refined_edge ρ g d
  let t := if s then Pos g b.1 else !(Pos g b.1)
  have first : u.bankEndpoint t=g • d.bankEndpoint s := by
    cases hs : b.2.2
    · simpa [s,t,hs,DevelopedEdge.bankEndpoint] using h₂
    · simpa [s,t,hs,DevelopedEdge.bankEndpoint] using h₁
  have last : u.bankEndpoint (!t)=g • d.bankEndpoint (!s) := by
    cases hs : b.2.2
    · simpa [s,t,hs,DevelopedEdge.bankEndpoint] using h₁
    · simpa [s,t,hs,DevelopedEdge.bankEndpoint] using h₂
  have turn := translated_bank_from_ordered_edge K.ir (K.refined_site_action_isometric ρ) g d u s t first last
  rw [present] at turn
  have moved : (⟨Perm g b.1,u.nativeBank t⟩ : Bank)=g • b := turn
  rw [←moved,occupied_bank_label_of_edge,h]
  rfl

theorem ContactArtinChart.occupied_bank_labels_translate_iff (g : A) (b c : Bank) :
    letI := SiteAct
    letI := occupiedArtinBankAction K.ir (K.refined_site_action_isometric ρ)
    occupiedBankLabel (g • b)=occupiedBankLabel (g • c) ↔ occupiedBankLabel b=occupiedBankLabel c := by
  letI := SiteAct
  letI := occupiedArtinBankAction K.ir (K.refined_site_action_isometric ρ)
  have forward (h : A) (x y : Bank) (same : occupiedBankLabel x=occupiedBankLabel y) :
      occupiedBankLabel (h • x)=occupiedBankLabel (h • y) := by
    rw [K.occupied_bank_label_natural ρ h x,K.occupied_bank_label_natural ρ h y]
    exact Prod.ext (congrArg (Perm h) (congrArg Prod.fst same))
      (congrArg (K.moveFiniteWall ρ h) (congrArg Prod.snd same))
  exact ⟨fun same=>by simpa only [inv_smul_smul] using forward g⁻¹ (g • b) (g • c) same,
    forward g b c⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.ContactArtinChart.occupied_bank_label_natural
