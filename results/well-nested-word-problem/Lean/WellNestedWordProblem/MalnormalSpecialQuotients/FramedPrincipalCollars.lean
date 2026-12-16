import WellNestedWordProblem.MalnormalSpecialQuotients.ActualDualCarrierFamilies
import WellNestedWordProblem.MalnormalSpecialQuotients.FramedCarrierCoordinates
import WellNestedWordProblem.MalnormalSpecialQuotients.ElevationIntervalConvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalCollarCrossings

/-! Read the framed peripheral hulls on the cosets of the
original group. All representatives can use the original slice;
a finite set of frame translates supplies the collar centres. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Q I T : Type} [GroupLaw G] [Group Q] [Finite Q] [Fintype I] {ev : T→G}
local notation "Γ" => (G×Q)
local instance instGroupLawProd_wNMSQTFramedPrincipalCollars : GroupLaw Γ := WNPlane.projectLaw Γ
variable {seeds : List (Set (G×Q))} (disc : Discrete seeds)
local notation "D" => (regionDistance (principal seeds 1))
local notation "site" => (groupSite disc)

@[instance_reducible] def framedPrincipalSliceAction : MulAction G (Vertices seeds) :=
  let act := vertexAction disc
  {
    smul := fun g x=>act.smul (g,1) x
    one_smul := fun x=>act.one_smul x
    mul_smul := fun g h x=>by
      have same : ((g,1) : G×Q)*(h,1)=(g*h,1) := congrArg (Prod.mk (g*h)) (mul_one (1 : Q))
      change act.smul (g*h,1) x=act.smul (g,1) (act.smul (h,1) x)
      rw [←same]
      exact act.mul_smul (g,1) (h,1) x }


theorem framed_principal_slice_isometric (g : G) (x y : Vertices seeds) :
    letI := framedPrincipalSliceAction (Q:=Q) disc
    (D).d (g • x) (g • y)=(D).d x y :=
  translated_distance ((g,1) : Γ) (x.property.symm.trans y.property)

structure FramedPrincipalCollars (P : I → Subgroup G) where
  carrier : Coset P → Set (Vertices seeds)
  δ : ℕ
  bound : ℕ
  hyperbolic : Rips.FourPoint D δ
  convex : ∀ c,Convex D (carrier c)
  overlap : ∀ {c d},c≠d → OverlapBound D (carrier c) (carrier d) (4*δ) bound
  contains : ∀ i (g : G),site ((g,1) : Γ)∈carrier (representative P i g)
  moves : letI := framedPrincipalSliceAction (Q:=Q) disc
    ∀ (g : G) c x,g • x∈carrier (g • c) ↔ x∈carrier c
  near : letI := framedPrincipalSliceAction (Q:=Q) disc
    ∀ i,∃ R,∀ x∈carrier (representative P i 1),∃ g∈P i,∃ q : Q,(D).d x (g • site ((1,q) : Γ))≤R

theorem framed_principal_dual_has_slice_collars (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C)
    (family : LocalFamily seeds)
    (stabs : letI : Group (G×Q) := Electric.Combing.toGroup (G×Q)
      letI := vertexAction disc
      ∀ x : Vertices seeds,Finite (MulAction.stabilizer (G×Q) x))
    (P : I→Subgroup G) (R : I→ℕ) (qc : ∀ i,IsQuasiconvex m (P i) (R i))
    (almost : ∀ i j (g : G),Infinite (P i⊓(P j).map (MulAut.conj g).toMonoidHom : Subgroup G) →
      i=j ∧ g∈P i) :
    Nonempty (FramedPrincipalCollars (Q:=Q) disc P) := by
  let n := finiteFrameMarking (Q:=Q) m
  let native : Group Γ := inferInstance
  let cube : Group Γ := Electric.Combing.toGroup Γ
  have group_eq : native=cube := Group.ext rfl
  let CarrierData (gr : Group Γ) : Prop :=
    let _ : Group Γ := gr
    let _ : Monoid Γ := gr.toMonoid
    let _ : MulOneClass Γ := gr.toMulOneClass
    ∃ (A : I→Subgroup Γ) (e : Coset P≃Coset A),
      (∀ i (g : Γ),g∈A i ↔ g.1∈P i) ∧
      (∀ i (g : G),e (representative P i g)=representative A i ((g,1) : Γ)) ∧
      (∀ (g : G) c,e (g • c)=((g,1) : Γ) • e c) ∧
      ∀ i j (g : Γ),Infinite (A i⊓(A j).map (MulAut.conj g).toMonoidHom : Subgroup Γ) →
        i=j ∧ g∈A i
  have withProduct : CarrierData native :=
    ⟨_,framedCarrierCoordinates (Q:=Q) P,(fun _ _=>Iff.rfl),(fun _ _=>rfl),
      framed_carrier_coordinates_natural P,framed_peripherals_almost_malnormal P almost⟩
  let _ : Group Γ := cube
  let _ : Monoid Γ := cube.toMonoid
  let _ : MulOneClass Γ := cube.toMulOneClass
  obtain ⟨P',cEquiv,member,rep,moveCoset,framedAlmost⟩ : CarrierData cube :=
    group_eq ▸ withProduct
  let a := principal seeds (1 : Γ)
  let _ := vertexAction disc
  let _ := framedPrincipalSliceAction (Q:=Q) disc
  have conn (g : Γ) : (dualGraph seeds).Reachable a (translateChoice g a) :=
    ((vertexAction disc).smul g (site 1)).property
  have framedQC (i : I) : IsQuasiconvex n (P' i) (2+R i+4*(C+2)) := by
    change SetConvex (wordDistance n) (P' i : Set Γ) (2+R i+4*(C+2))
    have same : (P' i : Set Γ)={g | g.1∈P i} := Set.ext (member i)
    rw [same]
    exact framed_peripheral_is_quasiconvex (Q:=Q) m C (R i) hyp (P i) (qc i)
  obtain ⟨δ,M,R',geo,_,contains,_,overlap,near⟩ :=
    proper_principal_dual_has_translated_collars disc n (C+2)
      (finite_frame_hyperbolicity (Q:=Q) m C hyp) family stabs P'
      (fun i=>2+R i+4*(C+2)) framedQC framedAlmost
  let A (c : Coset P) := elevation P' a R' (cEquiv c)
  have memRoot (i : I) : (site 1 : Vertices seeds)∈hullRegion (P' i) a (R' i) := by
    apply contains i
    refine ⟨(1 : P' i),?_⟩
    exact translateChoice_one _
  have oneMove (g : G) (c : Coset P) (x : Vertices seeds) (inX : x∈A c) : g • x∈A (g • c) := by
    change regionMove a conn ((g,1) : Γ) x∈elevation P' a R' (cEquiv (g • c))
    rw [moveCoset]
    exact move_elevation P' a conn R' ((g,1) : Γ) (cEquiv c) inX
  refine ⟨⟨A,δ,M,geo,(fun c=>elevation_interval_convex P' a conn R' (cEquiv c)),
    (fun diff=>overlap _ _ (fun h=>diff (cEquiv.injective h))),?_ ,?_ ,?_⟩⟩
  · intro i g
    have hit := lift_elevation P' a conn R' i ((g,1) : Γ) _ (rep i g).symm _ (memRoot i)
    have same : regionMove a conn ((g,1) : Γ) (site 1)=site (g,1) := by
      apply Subtype.ext
      change translateChoice ((g,1) : Γ) (principal seeds (1 : Γ))=principal seeds ((g,1) : Γ)
      rw [translate_principal,mul_one]
    exact same ▸ hit
  · intro g c x
    refine ⟨fun h=>?_ ,oneMove g c x⟩
    have after := oneMove g⁻¹ (g • c) (g • x) h
    rwa [inv_smul_smul,inv_smul_smul] at after
  · intro i
    obtain ⟨B,approx⟩ := near (cEquiv (representative P i 1))
    refine ⟨B,?_⟩
    intro x atX
    obtain ⟨g,reads,close⟩ := approx x atX
    have h : g∈P' i := by
      have label : (cEquiv (representative P i 1)).label=i := congrArg Coset.label (rep i 1)
      have same : representative P' i g=representative P' i (1 : Γ) := by
        have eq := reads.trans (rep i 1)
        rwa [label] at eq
      have value : (QuotientGroup.mk (1:Γ) : Γ⧸P' i)=QuotientGroup.mk g :=
        ((coset_mk_inj P' i) same).symm
      simpa only [inv_one,one_mul] using QuotientGroup.eq.mp value
    refine ⟨g.1,(member i g).mp h,g.2,?_⟩
    change (dualGraph seeds).dist x.val (translateChoice ((g.1,1) : Γ) (principal seeds (1,g.2)))≤B
    rw [translate_principal,Prod.mk_mul_mk,mul_one,one_mul]
    simpa only [translate_principal,mul_one] using close

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.framed_principal_dual_has_slice_collars
