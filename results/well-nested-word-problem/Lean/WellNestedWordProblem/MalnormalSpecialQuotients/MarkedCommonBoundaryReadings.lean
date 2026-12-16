import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedSignedBoundaryReadings
import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedBoundaryNormalCovers

/-! A common developed path reads the prescribed marked loops
in both preferred finite boundary models. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
noncomputable section

variable {H L M U V Z : Type} [Group H] [Group Z] [Finite L] [Finite M] [Finite U] [Finite V]
variable {E : L → L → Prop} {F : M → M → Prop}
variable (X : Local E U) (Y : Local F V) (o : U) (p : V)
variable (K : Subgroup (Artin E)) (J : Subgroup (Artin F)) [K.FiniteIndex] [J.FiniteIndex]
variable (A : PreparedMarkedBoundary (H:=H) X o K) (B : PreparedMarkedBoundary (H:=H) Y p J)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTMarkedCommonBoundaryReadings : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTMarkedCommonBoundaryReadings_1 : MulAction (loops Y p) (sites Y p) := Development.deck Y p
variable (T : Subgroup H)
variable (traceX : ∀ x : H,A.groupMap x∈basedDeck X o K ↔ x∈T)
variable (traceY : ∀ x : H,B.groupMap x∈basedDeck Y p J ↔ x∈T)

omit [Finite L] [Finite M] in
include traceX traceY in
theorem preferred_boundary_fibers_of_common_marking
    (chart : A.carrier ≃ B.carrier)
    (equivariant : ∀ (h : H) (x y : A.carrier), A.groupMap h • x.val=y.val ↔
      B.groupMap h • (chart x).val=(chart y).val) (x y : A.carrier) :
    (∃ k∈preferredBoundary X o K A.carrier,k • y.val=x.val) ↔
      (∃ k∈preferredBoundary Y p J B.carrier,k • (chart y).val=(chart x).val) := by
  constructor
  · rintro ⟨k,⟨keeps,atK⟩,eq⟩
    obtain ⟨h,rfl⟩ := A.stabilizer.symm ▸ keeps
    exact ⟨B.groupMap h,⟨B.stabilizer ▸ (show B.groupMap h∈B.groupMap.range from ⟨h,rfl⟩),
      (traceY h).mpr ((traceX h).mp atK)⟩,(equivariant h y x).mp eq⟩
  · rintro ⟨k,⟨keeps,atK⟩,eq⟩
    obtain ⟨h,rfl⟩ := B.stabilizer.symm ▸ keeps
    exact ⟨A.groupMap h,⟨A.stabilizer ▸ (show A.groupMap h∈A.groupMap.range from ⟨h,rfl⟩),
      (traceX h).mpr ((traceY h).mp atK)⟩,(equivariant h y x).mpr eq⟩

include traceX in
private theorem recognize_marked_intrinsic_reading (x : T) {c : Artin (adj A.preferred.model.Y)}
    (path : Path (refined A.preferred.model.Y) A.preferred.base c A.preferred.base)
    (label : labelHom A.preferred.model.Y c=(A.groupMap x.val).val) :
    c=intrinsicChartLabel X o K A T traceX x := by
  let _ : Finite A.preferred.model.W := A.preferred.finite
  let h : preferredBoundary X o K A.carrier :=
    ⟨A.groupMap x.val,A.stabilizer ▸ (show A.groupMap x.val∈A.groupMap.range from ⟨x.val,rfl⟩),
      (traceX x.val).mpr x.property⟩
  let e := refinedEquiv A.preferred.model.Y A.preferred.base
  let k := preferredBoundaryLoopEquiv X o K A.preferred h
  have eq : e ⟨c,path⟩=k := Subtype.ext label
  have read : (⟨c,path⟩ : loops (refined A.preferred.model.Y) A.preferred.base)=e.symm k :=
    e.injective (eq.trans (e.apply_symm_apply k).symm)
  exact congrArg Subtype.val read

include traceX traceY in
theorem marked_loop_readings_agree_in_common_group
    (rootX : baseSite X o∈A.carrier) (rootY : baseSite Y p∈B.carrier)
    (C : PreferredCarrierCoordinates X o A.preferred rootX)
    (D : PreferredCarrierCoordinates Y p B.preferred rootY)
    (chart : A.carrier ≃ B.carrier)
    (base : chart ⟨baseSite X o,rootX⟩=⟨baseSite Y p,rootY⟩)
    (equivariant : ∀ (h : H) (x y : A.carrier),A.groupMap h • x.val=y.val ↔
      B.groupMap h • (chart x).val=(chart y).val)
    (ir : ∀ a, ¬E a a)
    (tangent : CarrierTangent X o A.carrier → CarrierTangent Y p B.carrier)
    (positive : CarrierTangent X o A.carrier → Bool)
    (origins : ∀ d,chart (tangentInitial X o d)=
      if positive d then tangentInitial Y p (tangent d) else tangentTerminal Y p (tangent d))
    (ends : ∀ d,chart (tangentTerminal X o d)=
      if positive d then tangentTerminal Y p (tangent d) else tangentInitial Y p (tangent d))
    (φ : Artin (adj A.preferred.model.Y) →* Z) (ψ : Artin (adj B.preferred.model.Y) →* Z)
    (reads : ∀ d, φ (gen (adj A.preferred.model.Y) (preferredTangentWall A.preferred C d))=
      ψ (letter (adj B.preferred.model.Y) (preferredTangentWall B.preferred D (tangent d),positive d))) :
    ∀ x : T,φ (intrinsicChartLabel X o K A T traceX x)=ψ (intrinsicChartLabel Y p J B T traceY x) := by
  intro x
  let u : A.carrier := ⟨baseSite X o,rootX⟩
  let h : preferredBoundary X o K A.carrier :=
    ⟨A.groupMap x.val,A.stabilizer ▸ (show A.groupMap x.val∈A.groupMap.range from ⟨x.val,rfl⟩),
      (traceX x.val).mpr x.property⟩
  let k : preferredBoundary Y p J B.carrier :=
    ⟨B.groupMap x.val,B.stabilizer ▸ (show B.groupMap x.val∈B.groupMap.range from ⟨x.val,rfl⟩),
      (traceY x.val).mpr x.property⟩
  have member : A.groupMap x.val • u.val∈A.carrier := by
    have eq : A.groupMap x.val • A.carrier=A.carrier := h.property.1
    have hit : A.groupMap x.val • u.val∈A.groupMap x.val • A.carrier := Set.smul_mem_smul_set u.property
    simpa only [eq] using hit
  let v : A.carrier := ⟨A.groupMap x.val • u.val,member⟩
  have readMove : B.groupMap x.val • (chart u).val=(chart v).val :=
    (equivariant x.val u v).mp rfl
  have bu : C.site u=A.preferred.base := C.based
  have bv : C.site v=A.preferred.base :=
    ((C.fibers v u).mpr ⟨h.val,h.property,rfl⟩).trans bu
  have cu : D.site (chart u)=B.preferred.base := (congrArg D.site base).trans D.based
  have cv : D.site (chart v)=B.preferred.base :=
    ((D.fibers (chart v) (chart u)).mpr ⟨k.val,k.property,readMove⟩).trans cu
  have left : u.val.val⁻¹*v.val.val=(A.groupMap x.val).val := by
    change (1 : Artin E)⁻¹*((A.groupMap x.val).val*1)=_
    simp
  have right : (chart u).val.val⁻¹*(chart v).val.val=(B.groupMap x.val).val := by
    have moves := congrArg Subtype.val readMove
    change (B.groupMap x.val).val*(chart u).val.val=(chart v).val.val at moves
    have read : (chart u).val.val=1 := congrArg (fun t : B.carrier=>t.val.val) base
    rw [←moves,read,inv_one,one_mul,mul_one]
  obtain ⟨c,d,pathC,pathD,hc,hd,agree⟩ := signed_carrier_path_reads_compatible_displacements C D φ ψ
    ir A.convex chart tangent positive origins ends reads u v
  rw [bu,bv] at pathC
  rw [cu,cv] at pathD
  have sameX := recognize_marked_intrinsic_reading X o K A T traceX x pathC (hc.trans left)
  have sameY := recognize_marked_intrinsic_reading Y p J B T traceY x pathD (hd.trans right)
  rwa [sameX,sameY] at agree

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.marked_loop_readings_agree_in_common_group
