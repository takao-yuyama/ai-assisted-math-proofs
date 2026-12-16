import WellNestedWordProblem.MalnormalSpecialQuotients.IsometricCarrierTangentCharts
import WellNestedWordProblem.MalnormalSpecialQuotients.CommonIntrinsicReturnKernels
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedCommonBoundaryReadings

/-! An isometric equivariant identification of developed carriers
determines the common intrinsic quotient with its prescribed depth. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
attribute [local instance] deckWallAction
noncomputable section

variable {H L M U V : Type} [Group H] [Fintype L] [Fintype M] [Finite U] [Finite V]
variable {E : L → L → Prop} {F : M → M → Prop}
variable (X : Local E U) (Y : Local F V) (o : U) (p : V)
variable (K : Subgroup (Artin E)) (J : Subgroup (Artin F)) [K.FiniteIndex] [J.FiniteIndex]
variable (A : PreparedMarkedBoundary (H:=H) X o K) (B : PreparedMarkedBoundary (H:=H) Y p J)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTIsometricCommonBoundaryCovers : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTIsometricCommonBoundaryCovers_1 : MulAction (loops Y p) (sites Y p) := Development.deck Y p

variable (T : Subgroup H)
variable (traceX : ∀ x : H, A.groupMap x∈basedDeck X o K ↔ x∈T)
variable (traceY : ∀ x : H, B.groupMap x∈basedDeck Y p J ↔ x∈T)
variable (chart : A.carrier ≃ B.carrier)
variable (equivariant : ∀ (h : H) (x y : A.carrier), A.groupMap h • x.val=y.val ↔
  B.groupMap h • (chart x).val=(chart y).val)

set_option linter.unusedSectionVars false in
private theorem group_map_fixes_carrier (h : H) :
    A.groupMap h • A.carrier = A.carrier := by
  change A.groupMap h∈MulAction.stabilizer (loops X o) A.carrier
  rw [←A.stabilizer]
  exact ⟨h,rfl⟩

private def boundaryMove (h : H) (x : A.carrier) : A.carrier :=
  ⟨A.groupMap h • x.val, Eq.mp
    (congrArg (fun bank => A.groupMap h • x.val ∈ bank) (group_map_fixes_carrier X o K A h))
    (Set.smul_mem_smul_set x.property)⟩

set_option linter.unusedSectionVars false in
private theorem boundary_move_surjective (h : H) : Function.Surjective (boundaryMove X o K A h) := by
  intro x
  refine ⟨boundaryMove X o K A h⁻¹ x,Subtype.ext ?_⟩
  change A.groupMap h • (A.groupMap h⁻¹ • x.val) = x.val
  rw [map_inv,smul_inv_smul]

set_option maxHeartbeats 1200000 in
include traceX traceY equivariant in
theorem common_intrinsic_return_kernels_of_isometric_boundaries
    (irX : ∀ a, ¬E a a) (irY : ∀ b, ¬F b b)
    (iso : ∀ x y : A.carrier, (metric Y p).d (chart x).val (chart y).val = (metric X o).d x.val y.val)
    (shortX : ∀ {v : A.preferred.model.W} {g : Artin E},
      Path A.preferred.model.Y v g v → size E g≤4 → g=1)
    (shortY : ∀ {v : B.preferred.model.W} {g : Artin F},
      Path B.preferred.model.Y v g v → size F g≤4 → g=1)
    (givenX : FiniteIndexNormalSubgroup (loops X o)) (givenY : FiniteIndexNormalSubgroup (loops Y p))
    (rootX : baseSite X o∈A.carrier) (rootY : baseSite Y p∈B.carrier)
    (C : PreferredCarrierCoordinates X o A.preferred rootX)
    (D : PreferredCarrierCoordinates Y p B.preferred rootY)
    (base : chart ⟨baseSite X o,rootX⟩=⟨baseSite Y p,rootY⟩)
    (exactX : ∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈A.carrier → u.terminal∈A.carrier →
      v.initial∈A.carrier → u.actionWall (cosetSheetBase K)=v.actionWall (cosetSheetBase K) →
      ∃ k∈preferredBoundary X o K A.carrier, k • u.physicalWall=v.physicalWall)
    (exactY : ∀ (a : M) (u v : DevelopedEdge Y p a), u.initial∈B.carrier → u.terminal∈B.carrier →
      v.initial∈B.carrier → u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J) →
      ∃ k∈preferredBoundary Y p J B.carrier, k • u.physicalWall=v.physicalWall) :
    ∃ (Q : Type) (gr : Group Q) (_ : Finite Q),
      letI := gr
      ∃ (πX : Artin (adj A.preferred.model.Y) →* Q) (πY : Artin (adj B.preferred.model.Y) →* Q),
        (markedReturnKernel X o K A πX).comap A.groupMap =
          (markedReturnKernel Y p J B πY).comap B.groupMap ∧
        (markedReturnKernel X o K A πX).comap A.groupMap ≤
          (completionDepth X o K A givenX).toSubgroup.comap A.groupMap ∧
        (markedReturnKernel Y p J B πY).comap B.groupMap ≤
          (completionDepth Y p J B givenY).toSubgroup.comap B.groupMap := by
  let tangent := unorderedTangent chart iso irX irY
  let direction := chartDirection chart iso irX irY
  have origin (d : CarrierTangent X o A.carrier) : chart (tangentInitial X o d) =
      if direction d then tangentInitial Y p (tangent d) else tangentTerminal Y p (tangent d) :=
    (signed_tangent_chart_endpoints chart iso irX irY (d,true)).1
  have tip (d : CarrierTangent X o A.carrier) : chart (tangentTerminal X o d) =
      if direction d then tangentTerminal Y p (tangent d) else tangentInitial Y p (tangent d) :=
    (signed_tangent_chart_endpoints chart iso irX irY (d,true)).2
  let f := boundaryMove X o K A
  have moveX (h : H) (x : A.carrier) : (f h x).val = A.groupMap h • x.val := rfl
  have moveY (h : H) (x : A.carrier) : (chart (f h x)).val = B.groupMap h • (chart x).val :=
    ((equivariant h x (f h x)).mp rfl).symm
  have both (h : H) (d e : CarrierTangent X o A.carrier) :
      A.groupMap h • tangentPhysicalWall d = tangentPhysicalWall e ↔
        B.groupMap h • tangentPhysicalWall (tangent d) = tangentPhysicalWall (tangent e) :=
    tangent_chart_translates_physical_wall chart iso irX irY _ _ (f h)
      (boundary_move_surjective X o K A h) (moveX h) (moveY h) d e
  have left (d e : CarrierTangent X o A.carrier) :
      preferredTangentWall A.preferred C d = preferredTangentWall A.preferred C e ↔
        ∃ h : T, A.groupMap h.val • tangentPhysicalWall d = tangentPhysicalWall e := by
    rw [preferred_tangent_wall_eq_iff_physical_orbit A.preferred C exactX]
    constructor
    · rintro ⟨g,⟨inA,inK⟩,move⟩
      obtain ⟨h,rfl⟩ := A.stabilizer.symm ▸ inA
      exact ⟨⟨h,(traceX h).mp inK⟩,move⟩
    · rintro ⟨h,move⟩
      exact ⟨A.groupMap h.val,⟨group_map_fixes_carrier X o K A h.val,(traceX h.val).mpr h.property⟩,move⟩
  have right (d e : CarrierTangent Y p B.carrier) :
      preferredTangentWall B.preferred D d = preferredTangentWall B.preferred D e ↔
        ∃ h : T, B.groupMap h.val • tangentPhysicalWall d = tangentPhysicalWall e := by
    rw [preferred_tangent_wall_eq_iff_physical_orbit B.preferred D exactY]
    constructor
    · rintro ⟨g,⟨inB,inJ⟩,move⟩
      obtain ⟨h,rfl⟩ := B.stabilizer.symm ▸ inB
      exact ⟨⟨h,(traceY h).mp inJ⟩,move⟩
    · rintro ⟨h,move⟩
      exact ⟨B.groupMap h.val,⟨group_map_fixes_carrier Y p J B h.val,(traceY h.val).mpr h.property⟩,move⟩
  have same (d e : CarrierTangent X o A.carrier) :
      preferredTangentWall A.preferred C d = preferredTangentWall A.preferred C e ↔
        preferredTangentWall B.preferred D (tangent d) = preferredTangentWall B.preferred D (tangent e) :=
    (left d e).trans ((exists_congr (fun h : T => both h.val d e)).trans (right _ _).symm)
  have stable (d e : CarrierTangent X o A.carrier)
      (eq : preferredTangentWall A.preferred C d = preferredTangentWall A.preferred C e) :
      direction d = direction e := by
    obtain ⟨h, move⟩ := (left d e).mp eq
    exact tangent_chart_direction_is_invariant chart iso irX irY _ _ (f h.val)
      (boundary_move_surjective X o K A h.val) (moveX h.val) (moveY h.val) d e move
  obtain ⟨v,points,readVertices⟩ := preferred_vertices_from_common_developed_chart X Y o p A.preferred B.preferred
    C D chart base (preferred_boundary_fibers_of_common_marking X Y o p K J A B T traceX traceY chart equivariant)
  obtain ⟨b,s,readLabels,readSigns,edges⟩ := signed_preferred_chart_from_tangents C D chart v readVertices tangent
    (signed_tangent_chart_is_surjective chart iso irX irY) direction same stable origin tip
  apply common_intrinsic_return_kernels_of_signed_boundaries X Y o p K J A B irX irY shortX shortY
    givenX givenY T traceX traceY b s v points edges
  let R := adj A.preferred.model.Y
  let S := adj B.preferred.model.Y
  let S' := pulledBoundaryRelation S b
  let α := toCommonBoundaryLeft (E:=R) (F:=S')
  let β := toCommonBoundaryRight (E:=R) (F:=S')
  let e := pulledBoundaryArtinEquiv (F:=S) b s
  let ψ := β.comp e.symm.toMonoidHom
  have reads (d : CarrierTangent X o A.carrier) :
      α (gen R (preferredTangentWall A.preferred C d)) =
        ψ (letter S (preferredTangentWall B.preferred D (tangent d),direction d)) := by
    let a := preferredTangentWall A.preferred C d
    change α (gen R a)=ψ (letter S (preferredTangentWall B.preferred D (tangent d),direction d))
    rw [←readLabels d,←readSigns d]
    have term : e (gen S' a)=letter S (b a,s a) :=
      signed_artin_map_gen (E:=S') (F:=S) b s (fun _ _ h=>h) a
    have back : e.symm (letter S (b a,s a))=gen S' a :=
      e.injective ((e.apply_symm_apply _).trans term.symm)
    change α (gen R a)=β (e.symm (letter S (b a,s a)))
    rw [back]
    exact (Artin.reindex_gen ..).trans (Artin.reindex_gen ..).symm
  exact marked_loop_readings_agree_in_common_group X Y o p K J A B T traceX traceY rootX rootY C D chart base equivariant
    irX tangent direction origin tip α ψ reads

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.common_intrinsic_return_kernels_of_isometric_boundaries
