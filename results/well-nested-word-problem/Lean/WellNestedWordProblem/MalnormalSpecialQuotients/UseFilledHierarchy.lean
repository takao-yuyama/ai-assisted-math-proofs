import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedFilledHierarchy
import WellNestedWordProblem.MalnormalSpecialQuotients.RestrictedFilledStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedCutMiddle
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualModelSubgroups

/-! The actual filled hierarchy reduces model preservation to the
combination theorem for the almost malnormal quasiconvex tree splittings. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth FillingWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
noncomputable section

def AlmostMalnormalTreeCombination : Prop :=
  ∀ {A G V T : Type} [Group A] [Group G] {gen : T → A},
    letI := WNPlane.projectLaw A
    ∀ (m : Marking gen) (C : ℕ), Rips.FourPoint (wordDistance m) C →
    ∀ (f : G →* A), Function.Injective f →
      (∃ R, SetConvex (wordDistance m) (f.range : Set A) R) →
    ∀ (X : SimpleGraph V) [MulAction G V],
      X.IsTree → (∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) →
      WithoutInversions G X → Cocompact (A := G) X →
      (∀ u v, X.Adj u v →
        let H : Subgroup G := MulAction.stabilizer G u ⊓ MulAction.stabilizer G v
        (∃ R, SetConvex (wordDistance m) (H.map f : Set A) R) ∧
        ∀ g : G, Infinite (H ⊓ H.map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ H) →
      (∀ v : V, VirtualFiniteSpecialModel (MulAction.stabilizer G v)) →
      VirtualFiniteSpecialModel G

namespace DoubleDot.Stage

variable {L V I : Type} [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) (o : V) [∀ i, Finite (Z i).W]
local instance instFintypeHyperplane_wNMSQTUseFilledHierarchy : Fintype (Hyperplane X) := Fintype.ofFinite _
local instance instDecidableEqHyperplane_wNMSQTUseFilledHierarchy : DecidableEq (Hyperplane X) := Classical.decEq _

private abbrev Deck := End (Cube.Foot (X := X) (o,0))

set_option maxHeartbeats 3600000 in
theorem covered_filled_hierarchy_model (combine : AlmostMalnormalTreeCombination)
    (K : Subgroup (Deck (X := X) o)) [K.Normal]
    (M : FiniteIndexNormalSubgroup (Deck (X := X) o)) (faithful : OverlapFaithful Z o)
    (filled : FilledHierarchyData Z o faithful (QuotientGroup.mk' K) M.toSubgroup) :
    VirtualFiniteSpecialModel (M.toSubgroup.map (QuotientGroup.mk' K)) := by
  let A := Deck (X := X) o ⧸ K
  let π := QuotientGroup.mk' K
  let B := M.toSubgroup.map π
  let _ : B.Normal := Subgroup.Normal.map M.isNormal' π (QuotientGroup.mk'_surjective K)
  let _ : M.toSubgroup.FiniteIndex := M.isFiniteIndex'
  let _ : B.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective K)
  let _ : GroupLaw A := WNPlane.projectLaw A
  obtain ⟨U,gen,m,C,Q,hyp,geometry⟩ := filled.geometry
  obtain ⟨finite_qc,intersect_qc,conjugate_qc,inherit⟩ := quasiconvex_subgroup_rules m C hyp
  obtain ⟨Qb,bqc⟩ := finite_qc B inferInstance
  let H (j : ReachedStage Z o) := (reachedStageImage Z o j).map π
  let R (j : ReachedStage Z o) := (H j).subgroupOf B
  let rank (j : ReachedStage Z o) := (Finset.univ : Finset (Hyperplane X)).card - j.val.cuts.card
  have restrict_qc (D : Subgroup A) (S : ℕ) (qc : SetConvex (wordDistance m) (D : Set A) S) :
      ∃ T, SetConvex (wordDistance m) ((D.subgroupOf B).map B.subtype : Set A) T := by
    have read : (D.subgroupOf B).map B.subtype = B ⊓ D := by
      ext g
      exact ⟨by rintro ⟨b,hb,rfl⟩; exact ⟨b.property,hb⟩,
        fun h => ⟨⟨g,h.1⟩,h.2,rfl⟩⟩
    exact (congrArg (fun H : Subgroup A => ∃ T, SetConvex (wordDistance m) (H : Set A) T)
      read).mpr (intersect_qc B D Qb S bqc qc)
  have proven (d : ℕ) : ∀ j : ReachedStage Z o, rank j = d → VirtualFiniteSpecialModel (R j) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j count
      by_cases last : j.val.cuts = Finset.univ
      · have vmodel := filled.terminal j last
        obtain ⟨S,qR⟩ := restrict_qc (H j) Q (geometry (.inl j))
        have inside : (R j).map B.subtype ≤ H j := by
          rintro _ ⟨x,member,rfl⟩
          exact member
        have out := inherit (H j) ((R j).map B.subtype) Q S inside (geometry (.inl j)) qR vmodel
        exact model_transport ((R j).equivMapOfInjective B.subtype B.subtype_injective).symm out
      have pick : ∃ a : Hyperplane X, a ∉ j.val.cuts := by
        by_contra! all
        exact last (Finset.eq_univ_of_forall all)
      obtain ⟨wall,fresh⟩ := pick
      let c : ReachedCut Z o := ⟨j,wall,fresh⟩
      let _ := reachedCutAction Z o c faithful
      let H₀ := reachedStageImage Z o j
      let ρ := π.subgroupMap H₀
      let V₀ := ReachedCutVertex Z o c
      let X₀ := reachedCutGraph Z o c
      let Y := quotientGraph ρ.ker X₀
      let z := vertex (V := V₀) ρ.ker
      obtain ⟨action,tree,safe,moves,commutes,vertices,edges,_,_⟩ := (filled.cut_trees c).data_exists
      let _ := action
      let _ : MulAction (R j) (TreeFilling.Orbit ρ.ker V₀) :=
        Cover.intersectionAction (V := TreeFilling.Orbit ρ.ker V₀) B (H j)
      let incl := B.subtype.comp (R j).subtype
      have incl_injective := B.subtype_injective.comp (R j).subtype_injective
      have qc_parent : ∃ S, SetConvex (wordDistance m) (incl.range : Set A) S := by
        rw [MonoidHom.range_comp,Subgroup.range_subtype]
        exact restrict_qc (H j) Q (geometry (.inl j))
      obtain ⟨verts,eds,hitV,hitE⟩ := reached_cut_cocompact Z o c faithful
      have compact := Cover.intersection_action_cocompact B (H j) Y
        (image_cocompact ρ commutes ⟨⟨verts,hitV⟩,eds,hitE⟩)
      have side_image (v : V₀) (is_side : ∀ k, v ≠ .middle k) :
          (∃ S, SetConvex (wordDistance m) ((MulAction.stabilizer (R j) (z v)).map incl : Set A) S) ∧
            VirtualFiniteSpecialModel (MulAction.stabilizer (R j) (z v)) := by
        obtain ⟨j',g,card',eq⟩ := reached_cut_side_is_child Z o c faithful v is_side
        have previous : rank j' < d := by
          change rank j = d at count
          have strict : j.val.cuts.card < (Finset.univ : Finset (Hyperplane X)).card :=
            Finset.card_lt_card (Finset.ssubset_univ_iff.mpr last)
          dsimp only [rank]
          rw [card',Finset.card_insert_of_notMem fresh]
          dsimp only [rank] at count
          omega
        have child := ih (rank j') previous j' rfl
        let S := MulAction.stabilizer (R j) (z v)
        have read := Cover.restricted_filled_vertex_image H₀ π B v (vertices v)
        have eq' : S.map (R j).subtype = ((H j').map (MulAut.conj (π g)).toMonoidHom).subgroupOf B :=
          read.trans (congrArg (fun K : Subgroup (Deck (X := X) o) => (K.map π).subgroupOf B) eq |>.trans
            (congrArg (fun K : Subgroup A => K.subgroupOf B) (map_conjugated_subgroup π _ g)))
        obtain ⟨C',old⟩ := conjugate_qc (H j') (π g) Q (geometry (.inl j'))
        have geom : ∃ T, SetConvex (wordDistance m) (S.map incl : Set A) T := by
          rw [←Subgroup.map_map,eq']
          exact restrict_qc _ C' old
        have compare := Cover.restrict_conjugate B (H j') (π g)
        let e := (S.equivMapOfInjective (R j).subtype (R j).subtype_injective).trans
          ((MulEquiv.subgroupCongr (eq'.trans compare)).trans
            ((Cover.coverConjugation B (π g)).subgroupMap (R j')).symm)
        exact ⟨geom,model_transport e.symm child⟩
      have edge_data (u v : V₀) (edge : X₀.Adj u v) :
          let S := MulAction.stabilizer (R j) (z u) ⊓ MulAction.stabilizer (R j) (z v)
          (∃ T, SetConvex (wordDistance m) (S.map incl : Set A) T) ∧
          ∀ x : R j, Infinite (S ⊓ S.map (MulAut.conj x).toMonoidHom : Subgroup (R j)) → x ∈ S := by
        let S := MulAction.stabilizer (R j) (z u) ⊓ MulAction.stabilizer (R j) (z v)
        obtain ⟨k,g,_,eq⟩ := reached_cut_edge_is_represented Z o c faithful u v edge
        let J := (reachedMiddleImage Z o k).map π
        have read := Cover.restricted_filled_edge_image H₀ π B u v (edges u v edge)
        have eq' : S.map (R j).subtype = (J.map (MulAut.conj (π g)).toMonoidHom).subgroupOf B :=
          read.trans (congrArg (fun K : Subgroup (Deck (X := X) o) => (K.map π).subgroupOf B) eq |>.trans
            (congrArg (fun K : Subgroup A => K.subgroupOf B) (map_conjugated_subgroup π _ g)))
        obtain ⟨C',old⟩ := conjugate_qc J (π g) Q (geometry (.inr k))
        have geom : ∃ T, SetConvex (wordDistance m) (S.map incl : Set A) T := by
          rw [←Subgroup.map_map,eq']
          exact restrict_qc _ C' old
        have base := filled.almost_malnormal k
        have core : ((reachedMiddleImage Z o k).subgroupOf M.toSubgroup).map (π.subgroupMap M.toSubgroup) =
            J.subgroupOf B := Cover.subgroup_image_intersection M.toSubgroup π filled.kernel_in_cover _
        rw [core] at base
        have moved := almost_malnormal_under_equiv (J.subgroupOf B) (Cover.coverConjugation B (π g)) base
        rw [←Cover.restrict_conjugate B J (π g),←eq'] at moved
        have result := almost_malnormal_in_subgroup (S.map (R j).subtype) (R j) moved
        have back : (S.map (R j).subtype).subgroupOf (R j) = S :=
          Subgroup.comap_map_eq_self_of_injective (R j).subtype_injective S
        rw [back] at result
        exact ⟨geom,result⟩
      have vertex_model (v : V₀) : VirtualFiniteSpecialModel (MulAction.stabilizer (R j) (z v)) := by
        by_cases is_side : ∀ k, v ≠ .middle k
        · exact (side_image v is_side).2
        push Not at is_side
        obtain ⟨k,rfl⟩ := is_side
        obtain ⟨u,edge,side,old⟩ := middle_stabilizer_incident_side Z o c faithful k
        let v : V₀ := .middle k
        have original_eq := congrArg (fun K : Subgroup H₀ => K.map ρ) old
        have filled_eq : MulAction.stabilizer (H j) (z v) =
            MulAction.stabilizer (H j) (z u) ⊓ MulAction.stabilizer (H j) (z v) :=
          (vertices v).symm.trans (original_eq.trans (edges u v edge))
        have own_eq : MulAction.stabilizer (R j) (z v) =
            MulAction.stabilizer (R j) (z u) ⊓ MulAction.stabilizer (R j) (z v) :=
          congrArg (Subgroup.comap (Cover.toParent B (H j))) filled_eq
        let H₁ := MulAction.stabilizer (R j) (z u)
        let H₂ := MulAction.stabilizer (R j) (z v)
        obtain ⟨⟨Q₁,q₁⟩,model₁⟩ := side_image u side
        obtain ⟨⟨Q₂,q₂⟩,_⟩ := edge_data u v edge
        have contained : H₂ ≤ H₁ := (le_of_eq own_eq).trans inf_le_left
        have marked_middle : SetConvex (wordDistance m) (H₂.map incl : Set A) Q₂ :=
          (congrArg (fun E : Subgroup (R j) => SetConvex (wordDistance m) (E.map incl : Set A) Q₂) own_eq).mpr q₂
        let e₁ := H₁.equivMapOfInjective incl incl_injective
        let e₂ := H₂.equivMapOfInjective incl incl_injective
        exact model_transport e₂.symm (inherit (H₁.map incl) (H₂.map incl) Q₁ Q₂
          (Subgroup.map_mono contained) q₁ marked_middle (model_transport e₁ model₁))
      apply combine (G := R j) m C hyp incl incl_injective qc_parent Y tree
        (fun g _ _ edge => moves (Cover.toParent B (H j) g) edge)
        (fun g _ _ edge flip => safe (Cover.toParent B (H j) g) edge flip) compact
      · intro u v edge
        obtain ⟨_,a,b,e,rfl,rfl⟩ := (SimpleGraph.map_adj' z X₀ u v).mp edge
        exact edge_data a b e
      · intro v
        induction v using Quotient.inductionOn with
        | _ a => exact vertex_model a
  let j := initialReachedStage Z o
  have top : R j = ⊤ := by
    change (((reachedStageImage Z o j).map π).subgroupOf B) = ⊤
    rw [initial_reached_stage_top,Subgroup.map_top,MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K)]
    rfl
  exact model_transport ((MulEquiv.subgroupCongr top).trans Subgroup.topEquiv) (proven (rank j) j rfl)

end DoubleDot.Stage
end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.covered_filled_hierarchy_model
