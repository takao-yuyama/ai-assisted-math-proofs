import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedExactCorePieces
import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalIncidentOverlap
import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalConvexCoreWithSites
import WellNestedWordProblem.MalnormalSpecialQuotients.VisibleIncidentDarts
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexCosetCoreStabilizers

/-! Realize a visible coset piece inside the actual principal
dual. Its convex core contains one point on every selected
incident boundary, so the exact local covers apply. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
noncomputable section
set_option quotPrecheck false

variable {G V T J F : Type} [GroupLaw G] [MulAction G V] [Finite J] [Finite F]
variable {X : SimpleGraph V} {seeds : List (Set G)} {ev : T → G}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds) (family : LocalFamily seeds)
variable (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
local notation "D" => (regionDistance (principal seeds 1))
local notation "Bank" => (transverseDualBank project tree distinct included)
local notation "Proj" => (transverseDualProjection project tree distinct included)

variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
variable (i : Orbit G V) (n : OrbitMarking m i)
local notation "A" => (MulAction.stabilizer G i.out)
local notation "Chamber" => ({x : Vertices seeds | Proj x=i.out} : Set (Vertices seeds))

variable (H : Subgroup G) (U : Set V) (stable : ∀ (h : H) x,h.val • x∈U ↔ x∈U)
variable (z : G⧸H)
local notation "P" => (MulAction.stabilizer A z)
local notation "Jd" => (IncidentDart (X:=X) i.out)

set_option maxHeartbeats 3000000 in
include moves projectMoves family stabs hyp stable in
theorem visible_principal_core_piece_has_local_cover
    (s q : ℕ) (vertexNear : IsQuasiconvex m (A) s) (coreNear : IsQuasiconvex m H q)
    (sep : QuasiconvexSubgroupSeparability n.marking)
    (B₀ : ℕ) (hyper : Rips.FourPoint D B₀) (origin : Chamber)
    (allBank : ∀ d, (Bank d).Nonempty) (bankInj : Function.Injective Bank)
    (cross : ∀ (a b : X.Dart), Cross G a.fst a.snd b.fst b.snd)
    (apart : ∀ (d : X.Dart) (g : G), Infinite (edgeGroup G d.fst d.snd ⊓
      (edgeGroup G d.fst d.snd).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G d.fst d.snd)
    (d : J → X.Dart)
    (edgeBank : ∀ a : X.Dart, a.fst∈U → a.snd∈U →
      ∃ (j : J) (h : H), h.val • (d j).fst=a.fst ∧ h.val • (d j).snd=a.snd)
    (bad : F → A) (outside : ∀ j, bad j∉P) :
    letI := incidentDartAction moves i.out
    ∃ depth : FiniteIndexNormalSubgroup A,
      ∀ N : FiniteIndexNormalSubgroup A, N.toSubgroup≤depth.toSubgroup →
        ∃ L : Subgroup A, L.FiniteIndex ∧ P≤L ∧ (∀ t, bad t∉L) ∧
          ∀ (e : Jd) (a b : A), coreCosetSeesDart i.out H U e (a • z) →
            coreCosetSeesDart i.out H U e (b • z) →
              ((QuotientGroup.mk a : A⧸L)=QuotientGroup.mk b ↔
                ∃ k : A, k∈N.toSubgroup ∧ k • e=e ∧ k • (a • z)=b • z) := by
  classical
  let readCoset (a : A) (x : G⧸H) : G⧸H := a.val • x
  let incident := incidentDartAction moves i.out
  let result (group : Group A) : Prop :=
    letI := group
    ∃ depth : FiniteIndexNormalSubgroup A,
      ∀ N : FiniteIndexNormalSubgroup A, N.toSubgroup≤depth.toSubgroup →
        ∃ L : Subgroup A, L.FiniteIndex ∧
          (∀ a : A, readCoset a z=z → a∈L) ∧ (∀ t, bad t∉L) ∧
          ∀ (e : Jd) (a b : A), coreCosetSeesDart i.out H U e (readCoset a z) →
            coreCosetSeesDart i.out H U e (readCoset b z) →
            ((QuotientGroup.mk a : A⧸L)=QuotientGroup.mk b ↔
              ∃ k : A, k∈N.toSubgroup ∧ incident.smul k e=e ∧
                readCoset k (readCoset a z)=readCoset b z)
  let law : GroupLaw A := @WNPlane.projectLaw A (A).toGroup
  let _ := law
  let engine := @Electric.Combing.toGroup A law
  have groupAgreement : engine=(A).toGroup := Group.ext rfl
  change result (A).toGroup
  apply Eq.mp (congrArg result groupAgreement)
  let _ : Group A := engine
  let _ : Monoid A := engine.toMonoid
  let _ := vertexAction disc
  let _ : @MulAction A (Vertices seeds) engine.toMonoid := MulAction.compHom (Vertices seeds) (A).subtype
  let _ : @MulAction A (G⧸H) engine.toMonoid := MulAction.compHom (G⧸H) (A).subtype
  let _ : @MulAction A Jd engine.toMonoid :=
    { smul := incident.smul, one_smul := incident.one_smul, mul_smul := incident.mul_smul }
  let S := {a : Jd | coreCosetSeesDart i.out H U a z}
  have incidenceBank : HasOrbitBank P S :=
    finite_visible_incident_orbit_bank moves i.out H U stable d edgeBank z
  obtain ⟨I,fI,r,rBank,distinctR⟩ := orbit_bank_with_distinct_orbits (S:=S) incidenceBank
  let _ : Finite I := fI
  let _ : Fintype I := Fintype.ofFinite _
  let R (j : I) := (r j).val
  let Ap (d : Jd) := Bank d.val
  have natural (g : A) (a : Jd) : Ap (g • a)=g • Ap a :=
    (principal_boundary_bank_moves tree moves project projectMoves distinct included disc g.val a.val).symm
  have inj : Function.Injective Ap := fun _ _ eq=>Subtype.ext (bankInj eq)
  have cv : Convex D Chamber := transverse_dual_chamber_convex project tree distinct included i.out
  have PglobNear : ∃ R,IsQuasiconvex m ((P).map (A).subtype) R := by
    obtain ⟨a,atZ⟩ := Quotient.mk_surjective z
    have read : (P).map (A).subtype = A ⊓ H.map (MulAut.conj a).toMonoidHom :=
      (congrArg (fun x : G⧸H => (MulAction.stabilizer A x).map (A).subtype) atZ).symm.trans
        (mapped_coset_piece_stabilizer A H a)
    rw [read]
    obtain ⟨b,qB⟩ := WellNestedWordProblem.CubicalGeometry.Depth.conjugate_convex m C hyp H a coreNear
    exact subgroup_intersection_quasiconvex m _ _ s b vertexNear qB
  obtain ⟨rho,near⟩ := PglobNear
  have Pfixes : (P).map (A).subtype ≤ MulAction.stabilizer G Chamber := by
    rintro _ ⟨g,_,rfl⟩
    change g.val • Chamber=Chamber
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change Proj (g.val • y)=i.out
      rw [transverse_projection_equivariant project tree distinct included moves projectMoves disc,show Proj y=i.out from hy]
      exact g.property
    · intro hx
      refine ⟨g.val⁻¹ • x,?_ ,smul_inv_smul _ _⟩
      change Proj (g.val⁻¹ • x)=i.out
      rw [transverse_projection_equivariant project tree distinct included moves projectMoves disc,show Proj x=i.out from hx]
      exact ((A).inv_mem g.property : g.val⁻¹ • i.out=i.out)
  let point (j : I) : Chamber :=
    ⟨(allBank (R j)).choose, (r j).property ▸ (transverse_dual_bank_in_chamber project tree distinct included
      (R j) (allBank (R j)).choose_spec)⟩
  let F₀ := Finset.univ.image point
  obtain ⟨B,cvB,inChamber,fixed,bank,atBase,touches⟩ :=
    principal_chamber_has_convex_subgroup_core_with_sites disc m C hyp family stabs
      ((P).map (A).subtype) rho near Chamber cv origin F₀ Pfixes
  have ready (j : I) : (B∩Ap (r j)).Nonempty :=
    ⟨(point j).val,touches (point j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩),
      (allBank (R j)).choose_spec⟩
  have fixLocal : P≤MulAction.stabilizer A B := fun a h=>fixed ⟨a,h,rfl⟩
  have bankLocal : HasOrbitBank P B := by
    obtain ⟨K,fK,t,read⟩ := bank
    refine ⟨K,fK,t,?_⟩
    rw [←read]
    ext x
    constructor
    · rintro ⟨j,g,rfl⟩
      exact ⟨j,⟨g.val.val,⟨g.val,g.property,rfl⟩⟩,rfl⟩
    · rintro ⟨j,g,readG⟩
      obtain ⟨a,ha,eq⟩ := g.property
      refine ⟨j,⟨a,ha⟩,?_⟩
      change a.val • t j=x
      have same : a.val=g.val := eq
      rw [same]
      exact readG
  have bankPeripheral (j : I) : HasOrbitBank (MulAction.stabilizer A (Ap (r j))) (Ap (r j)) :=
    incident_bank_has_restricted_orbit_bank tree moves project projectMoves distinct included disc family i.out (R j) (r j).property
  obtain ⟨M₁,s₁⟩ := incident_banks_have_uniform_overlap tree moves project projectMoves distinct included disc family stabs
    i.out bankInj cross apart R (fun j=>(r j).property) (4*B₀)
  obtain ⟨M₂,s₂⟩ := incident_banks_have_uniform_overlap tree moves project projectMoves distinct included disc family stabs
    i.out bankInj cross apart R (fun j=>(r j).property) (8*B₀)
  let M := max (8*B₀) (max M₁ M₂)
  have rigid (a b : I) (g : P) (move : g.val • r a=r b) : a=b := distinctR a b g move
  have sepP : SubsetSeparable (P : Set A) := by
    obtain ⟨r₀,h⟩ := marked_vertex_coset_piece_quasiconvex m C q s hyp H coreNear i n vertexNear z
    exact separate_subgroup_as_set P (sep P r₀ h)
  have selects (e : Jd) (a : A) (h : coreCosetSeesDart i.out H U e (a • z)) :
      ∃ (j : I) (k : P), k.val • r j=a⁻¹ • e := by
    have v := (core_coset_sees_dart_equivariantly moves i.out H U stable a⁻¹ e (a • z)).mpr h
    change coreCosetSeesDart i.out H U (a⁻¹ • e) (a⁻¹ • (a • z)) at v
    rw [inv_smul_smul] at v
    have seen : a⁻¹ • e ∈ S := v
    rw [←rBank] at seen
    exact seen
  have isometry (g : A) (x y : Vertices seeds) : (D).d (g • x) (g • y)=(D).d x y :=
    translated_distance g.val (x.property.symm.trans y.property)
  have proper (x : Vertices seeds) (t : ℕ) : {g : A | (D).d x (g • x)≤t}.Finite := by
    change ((A).subtype ⁻¹' {g : G | (D).d x (g • x)≤t}).Finite
    exact (principal_metric_action_proper disc family stabs x t).preimage (A).subtype_injective.injOn
  exact exact_core_piece_has_finite_local_coset_read (V:=Vertices seeds) n.marking n.δ n.hyperbolic
    sep z sepP B origin.val atBase fixLocal bankLocal r Ap natural inj bankPeripheral rigid
    (region_geodesic (principal seeds 1)) isometry proper
    cvB (fun j=>transverse_dual_bank_convex project tree distinct included (R j)) ready B₀ M hyper (le_max_left ..)
    (fun g h a b ne x hx y hy=>(s₁ g h a b ne x hx y hy).trans ((le_max_left ..).trans (le_max_right ..)))
    (fun g h a b ne x hx y hy=>(s₂ g h a b ne x hx y hy).trans ((le_max_right ..).trans (le_max_right ..)))
    bad outside (coreCosetSeesDart i.out H U) selects

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.visible_principal_core_piece_has_local_cover
