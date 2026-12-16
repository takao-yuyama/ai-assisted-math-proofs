import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualAndCoreTables

/-! If a local coset observation reads precisely the orbits
of the common edge kernel, its transported boundary reading
agrees at both ends of the edge. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}
variable (H : Subgroup G) (U : Set V) (N : FiniteIndexNormalSubgroup G)

structure RepresentativeCoreRow (i : Orbit G V) where
  W : Type
  finite : Finite W
  inhabited : Nonempty W
  action : MulAction (MulAction.stabilizer G i.out) W
  read : (G⧸H)→W
  natural : letI := action
    ∀ (g : MulAction.stabilizer G i.out) (z : G⧸H),
      coreCosetVisible H U i.out z → read (g.val • z)=g • read z
  boundary : ∀ d : X.Dart, d.fst=i.out → ∀ q q' : G⧸H,
    coreCosetVisible H U d.fst q → coreCosetVisible H U d.snd q →
    coreCosetVisible H U d.fst q' → coreCosetVisible H U d.snd q' →
    (read q=read q' ↔ ∃ k : G, k∈N.toSubgroup ∧ k • d.fst=d.fst ∧ k • d.snd=d.snd ∧ k • q=q')

variable (rows : ∀ i : Orbit G V, RepresentativeCoreRow (X:=X) H U N i)
variable (moves : WNPlane.TreeAction.Preserves G X)
variable (stable : ∀ (h : H) x, h.val • x∈U ↔ x∈U)

include moves stable in
theorem transported_core_row_reads_edge_kernel_orbits (d : X.Dart) (q q' : G⧸H)
    (left : coreCosetVisible H U d.fst q) (right : coreCosetVisible H U d.snd q)
    (left' : coreCosetVisible H U d.fst q') (right' : coreCosetVisible H U d.snd q') :
    (localCoreObservation H (fun i=>(rows i).read) d.fst q =
      localCoreObservation H (fun i=>(rows i).read) d.fst q') ↔
      ∃ k : G, k∈N.toSubgroup ∧ k • d.fst=d.fst ∧ k • d.snd=d.snd ∧ k • q=q' := by
  let t := vertexTransport G d.fst
  let i := vertexClass G d.fst
  let d' := translateTreeDart moves t⁻¹ d
  have first : d'.fst=i.out := (inv_smul_eq_iff.mpr (vertex_transport_smul G d.fst).symm)
  have visible (x : V) (r : G⧸H) (h : coreCosetVisible H U x r) :
      coreCosetVisible H U (t⁻¹ • x) (t⁻¹ • r) :=
    (core_coset_visibility_equivariant H U stable t⁻¹ x r).mpr h
  change (rows i).read (t⁻¹ • q) = (rows i).read (t⁻¹ • q') ↔ _
  rw [(rows i).boundary d' first _ _ (visible _ _ left) (visible _ _ right)
    (visible _ _ left') (visible _ _ right')]
  have move {P : Type} [MulAction G P] (k : G) (x : P) :
      (t*k*t⁻¹) • x = t • (k • (t⁻¹ • x)) := by rw [mul_smul,mul_smul]
  have back {P : Type} [MulAction G P] (k : G) (x : P) :
      (t⁻¹*k*t) • (t⁻¹ • x)=t⁻¹ • (k • x) := by rw [mul_smul, mul_smul, smul_inv_smul]
  constructor
  · rintro ⟨k,inN,p₁,p₂,p₃⟩
    refine ⟨t*k*t⁻¹,N.isNormal'.conj_mem k inN t,?_ ,?_ ,?_⟩
    · change (t*k*t⁻¹) • d.fst=d.fst
      rw [move,show k • (t⁻¹ • d.fst) = t⁻¹ • d.fst from p₁,smul_inv_smul]
    · change (t*k*t⁻¹) • d.snd=d.snd
      rw [move,show k • (t⁻¹ • d.snd) = t⁻¹ • d.snd from p₂,smul_inv_smul]
    · rw [move,p₃,smul_inv_smul]
  · rintro ⟨k,inN,p₁,p₂,p₃⟩
    have inN' : t⁻¹*k*t∈N.toSubgroup := by simpa only [inv_inv] using N.isNormal'.conj_mem k inN t⁻¹
    refine ⟨t⁻¹*k*t,inN',?_ ,?_ ,?_⟩
    · change (t⁻¹*k*t) • (t⁻¹ • d.fst)=t⁻¹ • d.fst
      rw [back,p₁]
    · change (t⁻¹*k*t) • (t⁻¹ • d.snd)=t⁻¹ • d.snd
      rw [back,p₂]
    · rw [back,p₃]

include moves stable in
theorem local_core_table_of_representative_rows
    (d : X.Dart) (g : G)
    (different : localCoreObservation H (fun i=>(rows i).read) d.fst (QuotientGroup.mk g) ≠
      localCoreObservation H (fun i=>(rows i).read) d.fst (QuotientGroup.mk 1)) :
    Nonempty (LocalCoreTable H U d.fst d.snd g) := by
  refine ⟨{
    W := fun i=>(rows i).W
    vertexAction := fun i=>(rows i).action
    finite := fun i=>(rows i).finite
    inhabited := fun i=>(rows i).inhabited
    read := fun i=>(rows i).read
    natural := fun i=>(rows i).natural
    trace := ?_
    different := different }⟩
  intro q q' aq bq aq' bq'
  have a := transported_core_row_reads_edge_kernel_orbits H U N rows moves stable d q q' aq bq aq' bq'
  have b := transported_core_row_reads_edge_kernel_orbits H U N rows moves stable d.symm q q' bq aq bq' aq'
  exact b.trans ((exists_congr (fun _=>and_congr_right (fun _=>by tauto))).trans a.symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.local_core_table_of_representative_rows
