import Mathlib.Algebra.Group.Action.Option
import WellNestedWordProblem.MalnormalSpecialQuotients.ActualPrincipalCorePieces
import WellNestedWordProblem.MalnormalSpecialQuotients.RepresentativeCoreRows

/-! Assemble a finite representative row from the exact
coset-piece covers. A selected pair of visible cosets can
be required to remain distinct in the row. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}
variable (moves : WNPlane.TreeAction.Preserves G X)
variable (H : Subgroup G) (U : Set V) (stable : ∀ (h : H) x, h.val • x∈U ↔ x∈U)
variable (i : Orbit G V)
local notation "A" => (MulAction.stabilizer G i.out)
local notation "Z" => (CoreCosets H U i.out)
local notation "Jd" => (IncidentDart (X:=X) i.out)

@[instance_reducible] private def optionAction {M W : Type} [Group M] [MulAction M W] : MulAction M (Option W) where
  smul a w := w.map (a • ·)
  one_smul w := by cases w <;> simp [one_smul]
  mul_smul a b w := by cases w <;> simp [mul_smul]

private theorem core_coset_subtype_stabilizer (z : Z) :
    letI := coreCosetAction H U stable i.out
    MulAction.stabilizer A z = MulAction.stabilizer A z.val := by
  let _ := coreCosetAction H U stable i.out
  ext g
  change g • z=z ↔ g • z.val=z.val
  exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩

set_option maxHeartbeats 1600000 in
include stable in
theorem finite_core_row_from_piece_covers
    (iso : HasOrbitBank H U) (left right : G⧸H) (different : left≠right)
    (piece : letI := incidentDartAction moves i.out
      ∀ (z : Z) (F : Type) [Finite F] (bad : F→A),
        (∀ t, bad t∉MulAction.stabilizer A z.val) →
        ∃ depth : FiniteIndexNormalSubgroup A,
          ∀ N : FiniteIndexNormalSubgroup A, N.toSubgroup≤depth.toSubgroup →
          ∃ L : Subgroup A, L.FiniteIndex ∧ MulAction.stabilizer A z.val≤L ∧ (∀ t, bad t∉L) ∧
            ∀ (e : Jd) (a b : A), coreCosetSeesDart i.out H U e (a • z.val) →
              coreCosetSeesDart i.out H U e (b • z.val) →
              ((QuotientGroup.mk a : A⧸L)=QuotientGroup.mk b ↔
                ∃ k : A, k∈N.toSubgroup ∧ k • e=e ∧ k • (a • z.val)=b • z.val)) :
    ∃ depth : FiniteIndexNormalSubgroup A,
      ∀ N : FiniteIndexNormalSubgroup G, N.toSubgroup.comap (A).subtype≤depth.toSubgroup →
        ∃ row : RepresentativeCoreRow (X:=X) H U N i,
          coreCosetVisible H U i.out left → coreCosetVisible H U i.out right → row.read left≠row.read right := by
  classical
  let _ := coreCosetAction H U stable i.out
  let _ := incidentDartAction moves i.out
  let inside := visible_core_cosets_have_finite_orbit_bank H U stable i.out iso
  obtain ⟨I,fI,z,read,distinct⟩ := orbit_bank_with_distinct_orbits inside
  let _ : Finite I := fI
  have cover (x : Z) : ∃ j : I, ∃ g : A, g • z j=x := by
    have contained : x ∈ (Set.univ : Set Z) := Set.mem_univ _
    rw [←read] at contained
    obtain ⟨j,g,h⟩ := contained
    exact ⟨j,g.val,h⟩
  have disjoint (j k : I) (g : A) (read : g • z j=z k) : j=k :=
    distinct j k ⟨g,Subgroup.mem_top g⟩ read
  let Bad (j : I) := {_tag : Unit // ∃ a b : A, a • (z j).val=left ∧ b • (z j).val=right}
  let first {j : I} (x : Bad j) := x.property.choose
  let last {j : I} (x : Bad j) := x.property.choose_spec.choose
  have reads {j : I} (x : Bad j) : first x • (z j).val=left ∧ last x • (z j).val=right :=
    x.property.choose_spec.choose_spec
  let bad (j : I) (x : Bad j) := (first x)⁻¹*last x
  have outside (j : I) (x : Bad j) : bad j x∉MulAction.stabilizer A (z j).val := by
    intro fixes
    change ((first x)⁻¹*last x) • (z j).val=(z j).val at fixes
    rw [mul_smul] at fixes
    have eq := (inv_smul_eq_iff.mp fixes)
    rw [(reads x).1,(reads x).2] at eq
    exact different eq.symm
  choose depth exacts using fun j=>piece (z j) (Bad j) (bad j) (outside j)
  let D : Subgroup A := ⨅ j, (depth j).toSubgroup
  let _ : D.Normal := Subgroup.normal_iInf_normal (fun _=>inferInstance)
  let _ : D.FiniteIndex := Subgroup.finiteIndex_iInf (fun _=>inferInstance)
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup D, fun N below=>?_⟩
  let E := N.comap (A).subtype
  have deeper (j : I) : E.toSubgroup ≤ (depth j).toSubgroup := below.trans (iInf_le (fun j=>(depth j).toSubgroup) j)
  choose L index carries avoids fibres using fun j=>exacts j E (deeper j)
  let _ (j : I) : (L j).FiniteIndex := index j
  have contains (j : I) : MulAction.stabilizer A (z j)≤L j :=
    (core_coset_subtype_stabilizer H U stable i (z j)).symm ▸ carries j
  let _ := cosetWallAction L
  let W := Option (CosetWall L)
  let action : MulAction A W := optionAction
  let observe := cosetCoreObservation z L cover
  let row (x : G⧸H) : W := if h : coreCosetVisible H U i.out x then some (observe ⟨x,h⟩) else none
  have atVisible (x : Z) : row x.val=some (observe x) := dif_pos x.property
  refine ⟨{
    W := W
    finite := inferInstance
    inhabited := ⟨none⟩
    action := action
    read := row
    natural := ?_
    boundary := ?_ },?_⟩
  · intro g x hx
    let y : Z := ⟨x,hx⟩
    change row (g • y).val=action.smul g (row y.val)
    rw [atVisible,atVisible]
    exact congrArg some (coset_core_observation_equivariant z L cover disjoint contains g y)
  · intro e atV q q' l r l' r'
    let p : Z := ⟨q,atV ▸ l⟩
    let p' : Z := ⟨q',atV ▸ l'⟩
    change row p.val=row p'.val ↔ _
    rw [atVisible,atVisible,Option.some_inj]
    have reads (j : I) (a b : A)
        (ha : coreCosetSeesDart i.out H U ⟨e,atV⟩ (a • z j).val)
        (hb : coreCosetSeesDart i.out H U ⟨e,atV⟩ (b • z j).val) :
        ((QuotientGroup.mk a : A⧸L j)=QuotientGroup.mk b ↔
          ∃ k : A, k∈E.toSubgroup ∧ k • (⟨e,atV⟩ : Jd)=⟨e,atV⟩ ∧ k • (a • z j)=b • z j) := by
      refine (fibres j (⟨e,atV⟩ : Jd) a b ha hb).trans ⟨?_,?_⟩
      · rintro ⟨k,inside,fix,eq⟩
        exact ⟨k,inside,fix,Subtype.ext eq⟩
      · rintro ⟨k,inside,fix,eq⟩
        exact ⟨k,inside,fix,congrArg Subtype.val eq⟩
    let _ := E.isNormal'
    have read := finite_core_observation_fibers_along_boundary z L cover disjoint contains E.toSubgroup
      (⟨e,atV⟩ : Jd) (fun q=>coreCosetSeesDart i.out H U ⟨e,atV⟩ q.val) reads
      (show coreCosetSeesDart i.out H U ⟨e,atV⟩ p.val from ⟨l,r⟩)
      (show coreCosetSeesDart i.out H U ⟨e,atV⟩ p'.val from ⟨l',r'⟩)
    refine read.trans ⟨?_,?_⟩
    · rintro ⟨k,inE,fix,carry⟩
      exact ⟨k.val,inE,congrArg (fun e : Jd=>e.val.fst) fix,congrArg (fun e : Jd=>e.val.snd) fix,congrArg Subtype.val carry⟩
    · rintro ⟨k,inN,fst,snd,carry⟩
      let g : A := ⟨k,atV ▸ fst⟩
      exact ⟨g,inN,Subtype.ext (Dart.ext _ _ (Prod.ext fst snd)),Subtype.ext carry⟩
  · intro l r eq
    let x : Z := ⟨left,l⟩
    let y : Z := ⟨right,r⟩
    change row x.val=row y.val at eq
    rw [atVisible,atVisible,Option.some_inj] at eq
    have atPair : observe x=observe y := eq
    change cosetCoreObservation z L cover x=cosetCoreObservation z L cover y at eq
    obtain ⟨j,a,hx⟩ := cover x
    obtain ⟨k,b,hy⟩ := cover y
    rw [←hx,←hy,coset_core_observation_at_representative z L cover disjoint contains,
      coset_core_observation_at_representative z L cover disjoint contains] at eq
    have jk : j=k := congrArg Sigma.fst eq
    subst k
    let t : Bad j := ⟨(),a,b,congrArg Subtype.val hx,congrArg Subtype.val hy⟩
    have f₁ : (first t) • z j=x := Subtype.ext (reads t).1
    have f₂ : (last t) • z j=y := Subtype.ext (reads t).2
    have badEq : cosetCoreObservation z L cover ((first t) • z j)=
        cosetCoreObservation z L cover ((last t) • z j) := by
      rw [f₁,f₂]
      exact atPair
    rw [coset_core_observation_at_representative z L cover disjoint contains,
      coset_core_observation_at_representative z L cover disjoint contains] at badEq
    exact avoids j t (QuotientGroup.eq.mp (eq_of_heq (Sigma.mk.inj_iff.mp badEq).2))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_core_row_from_piece_covers
