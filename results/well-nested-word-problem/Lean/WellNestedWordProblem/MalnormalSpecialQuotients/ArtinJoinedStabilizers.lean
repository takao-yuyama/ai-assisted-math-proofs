import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinJoinedSupportGeometry
import WellNestedWordProblem.CubicalGeometry.TransportedCoverKernels
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexIntrinsic
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking

/-! A joined wall stabilizer acts cocompactly on its quasiconvex
bank support. Choosing a coorientation only takes a finite-index
subgroup. Finite germ orbits persist under this orientation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.CubicalGeometry.Gluing
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

set_option quotPrecheck false

variable {G L V I T : Type} [GroupLaw G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)] [MulAction G I]
variable {δ M : ℕ} {ev : T→G}
variable (C : I→Set (sites X o)) (active : (a : L) → I → Index E a → Prop)
variable (ir : ∀ a,¬E a a)
variable (pack : SpacedArtinCollars X o C active ir δ M)
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)
variable (collars : ∀ (g : G) i (x : sites X o),g • x∈C (g • i) ↔ x∈C i)
variable (labels : ∀ (g : G) (b c : OccupiedArtinBank X o),
  occupiedBankLabel (moveOccupiedArtinBank ir iso g b)=occupiedBankLabel (moveOccupiedArtinBank ir iso g c) ↔
    occupiedBankLabel b=occupiedBankLabel c)
variable (chosen : ∀ (g : G) i (b : OccupiedArtinBank X o),
  occupiedBankActive active (g • i) (moveOccupiedArtinBank ir iso g b) ↔ occupiedBankActive active i b)
variable (base : sites X o)

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) pack.convex pack.overlap pack.wide)
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Join" => (occupiedJoinedClass C active ir pack.convex pack.overlap pack.wide)
local notation "JAct" => (occupiedJoinedWallAction C active ir pack.convex pack.overlap pack.wide iso collars labels chosen)
local notation "OAct" => (artinOuterWallAction C active ir pack.convex pack.overlap pack.wide iso collars labels chosen base)
local notation "Move" => (fun g i x h=>Iff.mpr (collars g i x) h)

theorem occupied_joined_wall_orbits_finite [Finite (Orbit G (sites X o))]
    (balls : ∀ x : sites X o,{y | (metric X o).d x y≤1}.Finite) :
    letI := JAct
    Finite (Orbit G Joined) := by
  let _ := JAct
  let _ := occupiedArtinBankAction ir iso
  obtain ⟨banks,_⟩ := occupied_artin_banks_have_finite_orbit_banks ir iso balls
  obtain ⟨J,fin,r,read⟩ := banks
  let _ : Finite J := fin
  let reps (j : Option J) : Joined := j.elim none (Join ∘ r)
  apply Finite.of_surjective (point G ∘ reps)
  intro q
  obtain ⟨w,rfl⟩ := Quotient.mk_surjective q
  rcases w with _|⟨a,w⟩
  · exact ⟨none,rfl⟩
  · obtain ⟨b,rfl⟩ := Quotient.mk_surjective w
    obtain ⟨i,g,eq⟩ := read.symm ▸ (Set.mem_univ (⟨a,b⟩ : OccupiedArtinBank X o))
    refine ⟨some i,?_⟩
    have move : Join (g.val • r i)=g.val • Join (r i) :=
      occupied_joined_class_natural C active ir pack.convex pack.overlap pack.wide iso collars labels chosen g.val (r i)
    calc
      _ = point G (g.val • Join (r i)) := (orbit_move g.val (Join (r i))).symm
      _ = point G (Join (⟨a,b⟩ : OccupiedArtinBank X o)) := congrArg (point G) (move.symm.trans (congrArg Join eq))
      _ = _ := rfl

theorem oriented_artin_wall_orbits_finite [Finite (Orbit G (sites X o))]
    (balls : ∀ x : sites X o,{y | (metric X o).d x y≤1}.Finite) :
    letI := OAct
    Finite (Orbit G (Joined×ZMod 2)) := by
  let _ := JAct
  let _ := OAct
  let _ : Finite (Orbit G Joined) := occupied_joined_wall_orbits_finite C active ir pack iso collars labels chosen balls
  apply Canonical.finite_orbits_of_equivariant_finite_fibers (G:=G) (fun w : Joined×ZMod 2=>w.1) (fun _ _=>rfl)
  intro w
  exact Finite.of_injective (fun x : {z : Joined×ZMod 2 // z.1=w}=>x.val.2)
    (fun x y eq=>Subtype.ext (Prod.ext (x.property.trans y.property.symm) eq))

theorem oriented_artin_wall_stabilizers_quasiconvex [Finite (Orbit G (sites X o))]
    (m : Marking ev) (D : ℕ) (hyp : Rips.FourPoint (wordDistance m) D)
    (balls : ∀ x : sites X o,{y | (metric X o).d x y≤1}.Finite)
    (cofinite : letI := collarPointAction (G:=G) Move; Finite (Orbit G (CollarPoints C)))
    (proper : ∀ x r,{g : G | (metric X o).d x (g • x)≤r}.Finite) :
    letI := OAct
    ∀ w : Joined×ZMod 2,∃ R,IsQuasiconvex m (MulAction.stabilizer G w) R := by
  let _ := JAct
  let _ := OAct
  intro w
  let P := MulAction.stabilizer G w.1
  let Q := MulAction.stabilizer G w
  let support := occupiedJoinedSupport C active ir pack w.1
  have sub : Q≤P := equivariant_stabilizer_le Prod.fst (fun _ _=>rfl) w
  let _ : (Q.subgroupOf P).FiniteIndex :=
    stabilizer_finite_index_in_reference (fun z : Joined×ZMod 2=>z.1) (fun _ _=>rfl) w
      (Finite.of_injective (fun x : {z : Joined×ZMod 2 // z.1=w.1}=>x.val.2)
        (fun x y eq=>Subtype.ext (Prod.ext (x.property.trans y.property.symm) eq)))
  have qc : ∃ R,IsQuasiconvex m P R := by
    obtain ⟨w,j⟩ := w
    rcases w with _|w
    · refine ⟨0,?_⟩
      intro p _ _ i _
      exact ⟨p.v i,occupied_joined_none_fixed C active ir pack.convex pack.overlap pack.wide iso collars labels chosen (p.v i),
        by rw [(wordDistance m).refl]⟩
    · obtain ⟨a,k⟩ := w
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective k
      have live : support.Nonempty := by
        let d := b.representative
        have u := d.endpoint_on_own_bank b.2
        have eq : d.nativeBank b.2=b := Prod.ext (Subtype.ext b.representative_coset) rfl
        rw [eq] at u
        exact ⟨d.bankEndpoint b.2,⟨⟨a,b⟩,rfl,u⟩⟩
      obtain ⟨x,atX⟩ := live
      obtain ⟨R,close⟩ := occupied_joined_support_quasiconvex C active ir pack iso collars labels chosen cofinite
        (some ⟨a,Quotient.mk ((S a).wallSetoid) b⟩)
      have stable (g : G) (inP : g∈P) : g • support=support := by
        have fixed : g • (some ⟨a,Quotient.mk ((S a).wallSetoid) b⟩ : Joined)=_ := inP
        have moved := occupied_joined_support_moves C active ir pack iso collars labels chosen
        ext y
        constructor
        · rintro ⟨z,inZ,rfl⟩
          have hit := moved g _ z inZ
          rw [fixed] at hit
          exact hit
        · intro inY
          have inv : g⁻¹ • (some ⟨a,Quotient.mk ((S a).wallSetoid) b⟩ : Joined)=_ := P.inv_mem inP
          have hit := moved g⁻¹ _ y inY
          rw [inv] at hit
          exact ⟨g⁻¹ • y,hit,smul_inv_smul g y⟩
      obtain ⟨L,lip⟩ := orbit_lipschitz_of_finite_unit_ball x (OrdinaryHyperbolicity.geodesic m)
        iso (MullerSchupp.CenterGeometry.dist_translate m.norm) (marked_unit_ball_finite m)
      exact quasiconvex_cocompact_carrier_group_quasiconvex D hyp (geodesic X o)
        support R close x atX P stable
        (occupied_joined_support_has_orbit_bank C active ir pack iso collars labels chosen balls _)
        iso (MullerSchupp.CenterGeometry.dist_translate m.norm) (proper x) L lip
  obtain ⟨R,test⟩ := qc
  exact finite_index_in_ambient_is_quasiconvex m P sub test

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.oriented_artin_wall_stabilizers_quasiconvex
