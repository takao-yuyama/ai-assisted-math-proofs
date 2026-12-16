import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantArtinOuterWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCollarSpacing
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinUnitBankOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.CollarPointOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.JoinedWallSupportOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexOrbitStabilizer

/-! Both kinds of local wall data are controlled by the actual
occupied banks. Finite orbits of their supports give cocompactness.
Finite turn fibres bound the excursions away from those supports. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
noncomputable section

set_option quotPrecheck false

variable {G L V I : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)] [MulAction G I]
variable {δ M : ℕ}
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

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) pack.convex pack.overlap pack.wide)
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Join" => (occupiedJoinedClass C active ir pack.convex pack.overlap pack.wide)
local notation "Turn" => (selectedTurnSetForWall C active ir pack.convex pack.overlap pack.wide)
local notation "JAct" => (occupiedJoinedWallAction C active ir pack.convex pack.overlap pack.wide iso collars labels chosen)
include collars in
private theorem collarMove
    (g : G) (i : I) (x : sites X o) (inside : x∈C i) : g • x∈C (g • i) :=
  (collars g i x).mpr inside

def occupiedJoinedSupport (w : Joined) : Set (sites X o) :=
  {x | ∃ b,Join b=w ∧ x∈occupiedBankSupport b}

theorem occupied_joined_support_at_some (a : L) (w : (S a).Wall) :
    occupiedJoinedSupport C active ir pack (some ⟨a,w⟩)=(S a).joinedBankSupport w := by
  ext x
  constructor
  · rintro ⟨⟨b,d⟩,read,inBank⟩
    change (some ⟨b,(S b).wallClass d⟩ : Joined)=some ⟨a,w⟩ at read
    have same := Option.some.inj read
    have eq : b=a := congrArg Sigma.fst same
    subst b
    exact ⟨d,eq_of_heq (Sigma.mk.inj_iff.mp same).2,inBank⟩
  · rintro ⟨d,read,inBank⟩
    exact ⟨⟨a,d⟩,congrArg (fun k : (S a).Wall=>(some ⟨a,k⟩ : Joined)) read,inBank⟩

theorem occupied_joined_support_moves (g : G) (w : Joined) (x : sites X o) :
    letI := JAct
    x∈occupiedJoinedSupport C active ir pack w →
    g • x∈occupiedJoinedSupport C active ir pack (g • w) := by
  let _ := JAct
  let _ := occupiedArtinBankAction ir iso
  rintro ⟨b,rfl,side⟩
  have reading : Join (g • b)=g • Join b :=
    occupied_joined_class_natural C active ir pack.convex pack.overlap pack.wide iso collars labels chosen g b
  exact ⟨g • b,reading,by rw [occupied_bank_support_natural ir iso]; exact Set.smul_mem_smul_set side⟩

theorem occupied_joined_support_has_orbit_bank [Finite (Orbit G (sites X o))]
    (balls : ∀ x : sites X o,{y | (metric X o).d x y≤1}.Finite) :
    letI := JAct
    ∀ w : Joined,HasOrbitBank (MulAction.stabilizer G w) (occupiedJoinedSupport C active ir pack w) := by
  let _ := JAct
  let _ := occupiedArtinBankAction ir iso
  obtain ⟨banks,sites⟩ := occupied_artin_banks_have_finite_orbit_banks ir iso balls
  exact joined_wall_support_has_orbit_bank Join
    (occupied_joined_class_natural C active ir pack.convex pack.overlap pack.wide iso collars labels chosen)
    occupiedBankSupport (fun g b x h=>by
      rw [occupied_bank_support_natural ir iso]
      exact Set.smul_mem_smul_set h) banks sites

abbrev SupportedTurnPoints := {p : Joined×CollarPoints C // p.2.2.val∈Turn p.1 p.2.1}

include collars labels chosen in
@[instance_reducible] def supportedTurnPointAction : MulAction G (SupportedTurnPoints C active ir pack) :=
  letI := JAct
  letI := collarPointAction (collarMove C collars)
  {
    smul := fun g p=>⟨(g • p.val.1,g • p.val.2),by
      change g • p.val.2.2.val∈Turn (g • p.val.1) (g • p.val.2.1)
      exact (selected_artin_turn_set_natural C active ir pack.convex pack.overlap pack.wide iso collars labels chosen
        pack.back g p.val.1 p.val.2.1 p.val.2.2.val).mpr p.property⟩
    one_smul := fun p=>Subtype.ext (Prod.ext (one_smul G p.val.1) (one_smul G p.val.2))
    mul_smul := fun g h p=>Subtype.ext (Prod.ext (mul_smul g h p.val.1) (mul_smul g h p.val.2)) }

include iso labels chosen in
theorem occupied_joined_support_uniform_turn_distance
    (cofinite : letI := collarPointAction (collarMove C collars); Finite (Orbit G (CollarPoints C))) :
    ∃ B : ℕ,∀ w i x,x∈Turn w i → x∈C i →
      ∃ y∈occupiedJoinedSupport C active ir pack w,(metric X o).d x y≤B := by
  let _ := JAct
  let _ := collarPointAction (collarMove C collars)
  let _ : Finite (Orbit G (CollarPoints C)) := cofinite
  let _ := supportedTurnPointAction C active ir pack iso collars labels chosen
  let T := SupportedTurnPoints C active ir pack
  let point (t : T) := t.val.2
  have moves (g : G) (t : T) : point (g • t)=g • point t := rfl
  have finite (u : CollarPoints C) : Finite {t : T // point t=u} := by
    let F := {w : Joined // u.2.val∈Turn w u.1}
    let _ : Finite F := selected_turn_corrections_finite C active ir pack.convex pack.overlap pack.wide u.1 u.2.val
    apply Finite.of_injective (fun t=> (⟨t.val.val.1,by
      have src := t.val.property
      change t.val.val.2.2.val∈Turn t.val.val.1 t.val.val.2.1 at src
      have hit : t.val.val.2=u := t.property
      rwa [hit] at src⟩ : F))
    intro x y eq
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val eq) (x.property.trans y.property.symm)))
  let _ : Finite (Orbit G T) := Canonical.finite_orbits_of_equivariant_finite_fibers (G:=G) point moves finite
  have witness (t : T) : (occupiedJoinedSupport C active ir pack t.val.1).Nonempty := by
    have existsTurn : ∃ q,WallTurnAt C active ir pack.convex pack.overlap pack.wide t.val.1 t.val.2.1 q := by
      by_contra no
      have readable := t.property
      change t.val.2.2.val∈Turn t.val.1 t.val.2.1 at readable
      unfold selectedTurnSetForWall at readable
      simp only [dite_eq_right no,Set.mem_empty_iff_false] at readable
    obtain ⟨q,_,b,fit,read⟩ := existsTurn
    obtain ⟨y,atB,_⟩ := (S q.1).interface fit
    exact ⟨y,⟨⟨q.1,b⟩,read.symm,atB⟩⟩
  obtain ⟨B,near⟩ := uniformly_near_equivariant_support (metric X o) iso
    (fun t : T=>t.val.2.2.val) (fun _ _=>rfl)
    (fun t : T=>t.val.1) (fun _ _=>rfl)
    (occupiedJoinedSupport C active ir pack)
    (occupied_joined_support_moves C active ir pack iso collars labels chosen) witness
  exact ⟨B,fun w i x onTurn inC=>near ⟨(w,⟨i,⟨x,inC⟩⟩),onTurn⟩⟩

include iso labels chosen in
theorem occupied_joined_support_quasiconvex
    (cofinite : letI := collarPointAction (collarMove C collars); Finite (Orbit G (CollarPoints C))) :
    ∀ w : Joined,∃ Q,SetConvex (metric X o) (occupiedJoinedSupport C active ir pack w) Q := by
  obtain ⟨B,near⟩ := occupied_joined_support_uniform_turn_distance C active ir pack iso collars labels chosen cofinite
  intro w
  cases w with
  | none =>
    refine ⟨0,?_⟩
    rintro p ⟨b,read,_⟩ _ _ _
    cases b
    cases read
  | some w =>
    obtain ⟨a,w⟩ := w
    rw [occupied_joined_support_at_some]
    have turnClose : ∀ {t b},(S a).attach b t → ∀ x∈(S a).turn t,
        ∃ y∈(S a).joinedBankSupport ((S a).wallClass b),(metric X o).d x y≤B := by
      intro t b attached x inside
      let wall : Joined := some ⟨a,(S a).wallClass b⟩
      let turn : AllSelectedArtinTurns C active := ⟨a,t⟩
      have fit : WallTurnAt C active ir pack.convex pack.overlap pack.wide wall t.1 turn :=
        ⟨rfl,b,attached,rfl⟩
      have hit : x∈Turn wall t.1 := by
        rw [selected_turn_set_of_assigned_turn C active ir pack.convex pack.overlap pack.wide pack.back fit]
        exact inside
      have inC : x∈C t.1 := (S a).inside t inside
      have read := near wall t.1 x hit inC
      change ∃ y∈occupiedJoinedSupport C active ir pack (some ⟨a,(S a).wallClass b⟩),
        (metric X o).d x y≤B at read
      rwa [occupied_joined_support_at_some] at read
    obtain ⟨Q,close⟩ := (S a).joined_bank_support_quasiconvex_of_turn_distance pack.hyperbolic
      (geodesic X o) B turnClose
    exact ⟨Q,close w⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.occupied_joined_support_quasiconvex
