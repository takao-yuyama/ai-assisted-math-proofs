import WellNestedWordProblem.MalnormalSpecialQuotients.CoordinatedEdgeCutExtension
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedQuasiconvexCutExtensions
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexIntrinsic

/-! Extend an edge cut to the full vertex group. The extension
retains the prescribed stabilizer trace and reads compatible
coordinates on every point of the original edge group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G H T U : Type} [GroupLaw G] [GroupLaw H] {ev : T→G}
variable (P : Subgroup G) (f : H→*G) (K : Subgroup H) (trace : P.comap f=K)
variable {gen : U→K}

set_option maxHeartbeats 2200000 in
include trace in
theorem quasiconvex_cut_extends_to_ambient_vertex [P.FiniteIndex]
    (model : FiniteSpecialModel P) (m : Marking ev) (C : ℕ)
    (hyper : Rips.FourPoint (wordDistance m) C) (inj : Function.Injective f)
    (edgeQC : ∃ R,IsQuasiconvex m (K.map f) R)
    (n : letI := WNPlane.projectLaw K; Marking gen) (J : ℕ)
    (hyp : letI := WNPlane.projectLaw K; Rips.FourPoint (wordDistance n) J)
    (read : H→K) (natural : ∀ (h : K) x,read (h.val*x)=h*read x) (one : read 1=1)
    (A : Subgroup K) (q r : ℕ) (qc : letI := WNPlane.projectLaw K; SetConvex (wordDistance n) (A : Set K) q)
    (side : K→Bool)
    (apart : letI := WNPlane.projectLaw K
      ∀ x y,(wordDistance n).d x y≤1 →
        ¬Walls.NearSet (wordDistance n) r x (A : Set K) →
        ¬Walls.NearSet (wordDistance n) r y (A : Set K) → side x=side y)
    (stable : ∀ g∈A,∀ x,side (g*x)=side x) :
    letI : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
    ∃ (B : Subgroup G) (cut : G→Bool) (S : Set G),
      B.comap f=A.map K.subtype ∧ (∀ h : H,cut (f h)=side (read h)) ∧
      (∃ R,IsQuasiconvex m B R) ∧ HasOrbitBank B S ∧
      (∀ g∈B,∀ x,cut (g*x)=cut x) ∧
      (∀ x y,(wordDistance m).d x y≤1 → x∉S → y∉S → cut x=cut y) := by
  let _ := WNPlane.projectLaw K
  let _ := WNPlane.projectLaw P
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  obtain ⟨R,pQC⟩ := finite_index_quasiconvex m P
  have rankQC : SetConvex (wordDistance m) (P.subtype.range : Set G) R := by
    rw [Subgroup.range_subtype]
    exact pQC
  obtain ⟨Z,eval,mark,Cp,hypP,transfer⟩ :=
    marked_geometry_of_quasiconvex_embedding m C hyper P.subtype P.subtype_injective R rankQC
  let p := edgeToCoveredVertex P f K trace
  have range : P.subtype '' (p.range : Set P)=(K.map f : Set G) := by
    ext x
    constructor
    · rintro ⟨_,⟨h,rfl⟩,rfl⟩
      exact ⟨h.val,h.property,rfl⟩
    · rintro ⟨h,hh,rfl⟩
      exact ⟨p ⟨h,hh⟩,⟨⟨h,hh⟩,rfl⟩,rfl⟩
  have pInj : Function.Injective p := by
    intro x y eq
    exact Subtype.ext (inj (congrArg (fun z : P=>z.val) eq))
  obtain ⟨D,convex⟩ := (transfer (p.range : Set P)).mpr (range.symm ▸ edgeQC)
  let gp : Group P := @Electric.Combing.toGroup P (WNPlane.projectLaw P)
  let gk : Group K := @Electric.Combing.toGroup K (WNPlane.projectLaw K)
  let claim (grP : Group P) (grK : Group K) : Prop :=
    letI := grP
    letI := grK
    letI : MulOneClass P := grP.toMulOneClass
    letI : MulOneClass K := grK.toMulOneClass
    ∀ (p : K→*P) (A : Subgroup K), FiniteSpecialModel P → Function.Injective p →
      SetConvex (wordDistance mark) (p.range : Set P) D →
      SetConvex (wordDistance n) (A : Set K) q →
      (∀ x y,(wordDistance n).d x y≤1 →
        ¬Walls.NearSet (wordDistance n) r x (A : Set K) →
        ¬Walls.NearSet (wordDistance n) r y (A : Set K) → side x=side y) →
      (∀ g∈A,∀ x,side (g*x)=side x) →
      ∃ (A' : Subgroup P) (cut : P→Bool),A'.comap p=A ∧
        (∀ x,cut (p x)=side x) ∧ (∃ R,SetConvex (wordDistance mark) (A' : Set P) R) ∧
        (∀ g∈A',∀ x,cut (g*x)=cut x) ∧
        ∃ t,∀ x y,(wordDistance mark).d x y≤1 →
          ¬Walls.NearSet (wordDistance mark) t x (A' : Set P) →
          ¬Walls.NearSet (wordDistance mark) t y (A' : Set P) → cut x=cut y
  have native : claim gp gk := by
    let _ : Group P := gp
    let _ : Group K := gk
    let _ : MulOneClass P := gp.toMulOneClass
    let _ : MulOneClass K := gk.toMulOneClass
    intro p A model pInj convex qc apart stable
    obtain ⟨L,V,finL,finV,E,sy,ir,X,o,⟨e⟩⟩ := model
    let _ : Fintype L := Fintype.ofFinite L
    exact quasiconvex_cut_extends_through_marked_embedding X o e ir sy mark Cp hypP p pInj D convex
      n J hyp A q r qc side apart stable
  have fromNative : claim P.toGroup K.toGroup :=
    (congrArg₂ claim (Group.ext rfl : gp=P.toGroup) (Group.ext rfl : gk=K.toGroup)).mp native
  obtain ⟨A',cut,traceK,reads,qA',keeps,t,near⟩ := fromNative p A model pInj convex qc apart stable
  obtain ⟨wall,S,_,readsAll,bank,move,off⟩ :=
    cut_extension_with_prescribed_edge_reading P f K trace m mark read natural one A' cut t near keeps
  let B : Subgroup G := @Subgroup.map P P.toGroup G _ P.subtype A'
  have ambQC : ∃ R,IsQuasiconvex m B R := by
    change ∃ R,SetConvex (wordDistance m) (B : Set G) R
    exact (transfer (A' : Set P)).mp qA'
  exact ⟨B,wall,S,ambient_cut_stabilizer_trace_on_edge P f K trace A' A traceK,
    fun h=>(readsAll h).trans (reads (read h)),ambQC,bank,move,off⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.quasiconvex_cut_extends_to_ambient_vertex
