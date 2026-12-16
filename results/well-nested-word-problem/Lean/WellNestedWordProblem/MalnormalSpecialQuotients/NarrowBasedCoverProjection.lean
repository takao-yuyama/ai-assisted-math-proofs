import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCosetWallFibers
import WellNestedWordProblem.MalnormalSpecialQuotients.ActionCoverWallTracks
import WellNestedWordProblem.MalnormalSpecialQuotients.SupportedWallCollisions
import WellNestedWordProblem.MalnormalSpecialQuotients.NarrowVoltageWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexModels

/-! Narrow projects trivially in arbitrary based finite covers:
their coset labels have two coarser voltage readings, and deleting
unsupported walls preserves the minimal reading used in the bound. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section
variable {L V S : Type} {E : L→L→Prop} [MulAction (Artin E) S]
variable (X : Local E V) (o : V)

def NarrowActionWalls [Finite V] (s : S) (R : ℕ) (F : Set (Hyperplane (actionCover X S))) : Prop :=
  ∀ h∈F, ∀ k∈F, ∃ (a b : L) (u : DevelopedEdge X o a) (v : DevelopedEdge X o b),
    u.actionWall s=h ∧ v.actionWall s=k ∧ (metric X o).d u.initial v.initial≤R

theorem equal_action_walls_of_equal_voltage_in_narrow_set [Finite V] [Finite S]
    {Q : Type} [Group Q] (ρ : Artin E→*Q) (read : S→Q)
    (each : ∀ g t, read (g⁻¹ • t)=read t*ρ g) (s : S) (base : read s=1)
    (R : ℕ) (wide : VoltageSeparatesNearWalls X o ρ R)
    (F : Set (Hyperplane (actionCover X S))) (narrow : NarrowActionWalls X o s R F)
    {a : L} (u v : DevelopedEdge X o a) (left : u.actionWall s∈F) (right : v.actionWall s∈F)
    (same : u.finiteWall ρ=v.finiteWall ρ) : u.actionWall s=v.actionWall s := by
  obtain ⟨b,c,d,e,readD,readE,near⟩ := narrow _ left _ right
  have colD : b=a := congrArg (DoubleDot.color (actionCover X S)) readD
  have colE : c=a := congrArg (DoubleDot.color (actionCover X S)) readE
  subst b
  subst c
  have voltage (x y : DevelopedEdge X o a) (eq : x.actionWall s=y.actionWall s) :
      x.finiteWall ρ=y.finiteWall ρ := by
    have eq' := congrArg (mapWall (actionToVoltage X ρ read each)) eq
    simpa only [action_voltage_wall X o s ρ read each base] using eq'
  have eq := wide a d e near ((voltage d u readD).trans (same.trans (voltage e v readE).symm))
  exact readD.symm.trans ((same_physical_wall_gives_same_action_wall X o s d e eq).trans readE)

theorem coset_voltage_wall_agreement [Finite V] (J : Subgroup (Artin E))
    (N : FiniteIndexNormalSubgroup (Artin E)) (inside : J≤N.toSubgroup)
    {a b : L} (u : DevelopedEdge X o a) (v : DevelopedEdge X o b)
    (same : u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J)) :
    u.finiteWall (QuotientGroup.mk' N.toSubgroup)=v.finiteWall (QuotientGroup.mk' N.toSubgroup) := by
  let q := QuotientGroup.mk' N.toSubgroup
  let f := cosetVoltageRead J N inside
  let fEq := coset_voltage_read J N inside
  have eq := congrArg (mapWall (actionToVoltage X q f fEq)) same
  simpa only [action_voltage_wall X o (cosetSheetBase J) q f fEq (coset_voltage_base J N inside)] using eq

theorem projected_loop_subgroups_trivial_in_narrow_coset_covers [Fintype L] [Finite V]
    (R : ℕ) (ir : ∀ a, ¬E a a) (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin E), N.toSubgroup≤given.toSubgroup ∧
      ∀ J : Subgroup (Artin E), J.FiniteIndex → J≤N.toSubgroup →
        let s := cosetSheetBase J
        let Y := actionCover X (Artin E⧸J)
        ∀ (A B : Set (sites X o)), Convex (metric X o) A →
          NarrowActionWalls X o s R (actionCarrierWalls X o s A∩actionCarrierWalls X o s B) →
          ∀ x∈A, ∀ H : Subgroup (Artin E),
            (∀ h∈H, (∃ y∈A, y.val=x.val*h) ∧
              Path (CutLocal.cut Y (actionCarrierWalls X o s B)ᶜ)
                (actionPoint X o s x) h (actionPoint X o s x)) → H=⊥ := by
  classical
  obtain ⟨K₀,first⟩ := spread_cover X R
  let σ := QuotientGroup.mk' K₀.toSubgroup
  let _ : Fintype (Hyperplane (finiteCover X σ)) := Fintype.ofFinite _
  let count := Fintype.card (Hyperplane (finiteCover X σ))
  let wide := 2*(count+1)
  obtain ⟨K₁,second⟩ := spread_cover X wide
  let τ := QuotientGroup.mk' K₁.toSubgroup
  let N := given ⊓ (K₀ ⊓ K₁)
  refine ⟨N,fun _ h => h.1,?_⟩
  intro J finite inside
  let _ : J.FiniteIndex := finite
  dsimp only
  intro A B cvA narrow x hx H paths
  let s := cosetSheetBase J
  let Y := actionCover X (Artin E⧸J)
  let F := actionCarrierWalls X o s A∩actionCarrierWalls X o s B
  have J₀ : J≤K₀.toSubgroup := fun _ h => (inside h).2.1
  have J₁ : J≤K₁.toSubgroup := fun _ h => (inside h).2.2
  have coarse := voltage_spread_separates_near_walls X o σ R first
  have fine := voltage_spread_separates_near_walls X o τ wide second
  have collision (a b : L) (u : DevelopedEdge X o a) (v : DevelopedEdge X o b)
      (inU : u.actionWall s∈F) (inV : v.actionWall s∈F)
      (distance : (metric X o).d u.initial v.initial≤wide)
      (same : u.finiteWall σ=v.finiteWall σ) : u.physicalWall=v.physicalWall := by
    have cols : a=b := congrArg (DoubleDot.color (finiteCover X σ)) same
    subst b
    have common := equal_action_walls_of_equal_voltage_in_narrow_set X o σ (cosetVoltageRead J K₀ J₀)
      (coset_voltage_read J K₀ J₀) s (coset_voltage_base J K₀ J₀) R coarse F narrow u v inU inV same
    exact congrArg (Sigma.mk a) (fine a u v distance (coset_voltage_wall_agreement X o J K₁ J₁ u v common))
  let cut := CutLocal.cut Y (actionCarrierWalls X o s B)ᶜ
  have bounded (h : H) : size E h.val≤count := by
    obtain ⟨⟨y,hy,read⟩,loop⟩ := paths h.val h.property
    obtain ⟨v,value,walk⟩ := spell cut loop
    obtain ⟨w,eq,minimal,reduced⟩ := shorten cut walk
    have eval_ : eval E w=h.val := eq.trans value
    have length := length_le_of_supported_wall_collisions X o (fun _ u => u.finiteWall σ)
      (fun _ u => u.actionWall s∈F) collision ir A cvA x y hx hy w (by rw [eval_,read]) minimal
      (fun a sign p r split u u₀ u₁ at_ => ⟨⟨a,u,u₀,u₁,rfl⟩,
        action_wall_supported_of_cut_reading X o s _ x w _ reduced a sign p r split u at_⟩)
    rw [←eval_,size_eq E w minimal]
    exact length
  let _ : Finite H := (finite_ball E count).subset (fun z mem => bounded ⟨z,mem⟩) |>.to_subtype
  rw [Subgroup.eq_bot_iff_forall]
  intro z mem
  obtain ⟨n,pos,eq⟩ := (isOfFinOrder_of_finite (⟨z,mem⟩ : H)).exists_pow_eq_one
  exact (Artin.good_artin L E).2 z (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val eq⟩)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.projected_loop_subgroups_trivial_in_narrow_coset_covers
