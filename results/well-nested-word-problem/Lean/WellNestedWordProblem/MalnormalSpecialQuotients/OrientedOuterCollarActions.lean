import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantFiniteFibers
import WellNestedWordProblem.CubicalGeometry.OuterCollarWallSides
import WellNestedWordProblem.CubicalGeometry.CoarsenedWallAction

/-! A joined wall can be oriented by adding one bit. Equivariance
of the turn correction preserves this action on all exterior sites
of the collars. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.MalnormalSpecialQuotients
noncomputable section

variable {G V W : Type} [Group G] [MulAction G V] [MulAction G W]
variable (parity : W→V→ZMod 2) (base : V)
variable (changeBase : ∀ (g : G) w x,parity (g • w) (g • x)=parity w x+parity (g • w) (g • base))
variable (zero : ∀ w,parity w base=0)

include changeBase zero in
@[instance_reducible] def orientedParityAction : MulAction G (W×ZMod 2) where
  smul g w := (g • w.1,w.2+parity (g • w.1) (g • base))
  one_smul w := by
    change ((1 : G) • w.1,w.2+parity ((1 : G) • w.1) ((1 : G) • base))=w
    simp [zero]
  mul_smul g h w := by
    change ((g*h) • w.1,w.2+parity ((g*h) • w.1) ((g*h) • base))=
      (g • h • w.1,(w.2+parity (h • w.1) (h • base))+parity (g • h • w.1) (g • base))
    simp only [mul_smul]
    apply congrArg (Prod.mk (g • h • w.1))
    rw [changeBase g (h • w.1) (h • base),add_assoc]

variable {I : Type} [MulAction G I]
variable {C : I→Set V} (moves : ∀ (g : G) (i : I) x,x∈C i → g • x∈C (g • i))

@[instance_reducible] def collaredSiteAction : MulAction G (CollaredSites C) where
  smul g x := x.elim (fun v=>.inl (g • v)) (fun t=>.inr ⟨g • t.1,⟨g • t.2.val,moves g t.1 _ t.2.property⟩⟩)
  one_smul w := by
    cases w with
    | inl x => exact congrArg Sum.inl (one_smul G x)
    | inr t =>
      apply congrArg Sum.inr
      apply Sigma.ext (one_smul G t.1)
      have same : ∀ v, v∈C ((1 : G) • t.1) ↔ v∈C t.1 := by simp
      exact (Subtype.heq_iff_coe_eq same).mpr (one_smul G t.2.val)
  mul_smul g h w := by
    cases w with
    | inl x => exact congrArg Sum.inl (mul_smul g h x)
    | inr t =>
      apply congrArg Sum.inr
      apply Sigma.ext (mul_smul g h t.1)
      have same : ∀ v,v∈C ((g*h) • t.1) ↔ v∈C (g • h • t.1) := by rw [mul_smul]; exact fun _=>Iff.rfl
      exact (Subtype.heq_iff_coe_eq same).mpr (mul_smul g h t.2.val)

variable (turn : W→I→Set V)

def orientedOuterWallSign (w : W×ZMod 2) (x : CollaredSites C) : Bool :=
  decide (correctedWallParity parity turn w.1 x=w.2)

include changeBase zero in
theorem oriented_outer_wall_sign_natural
    (correction : ∀ (g : G) w i (x : C i),g • x.val∈turn (g • w) (g • i) ↔ x.val∈turn w i) :
    letI := orientedParityAction parity base changeBase zero
    letI := collaredSiteAction moves
    ∀ (g : G) (w : W×ZMod 2) (x : CollaredSites C),
      orientedOuterWallSign parity turn (g • w) (g • x)=orientedOuterWallSign parity turn w x := by
  let _ := orientedParityAction parity base changeBase zero
  let _ := collaredSiteAction moves
  intro g w x
  cases x with
  | inl x =>
    unfold orientedOuterWallSign
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change parity (g • w.1) (g • x)+0=w.2+parity (g • w.1) (g • base) ↔ parity w.1 x+0=w.2
    rw [add_zero,add_zero,changeBase,add_left_inj]
  | inr t =>
    unfold orientedOuterWallSign
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change parity (g • w.1) (g • t.2.val)+chamberFlag (turn (g • w.1) (g • t.1)) (g • t.2.val)=
      w.2+parity (g • w.1) (g • base) ↔ parity w.1 t.2.val+chamberFlag (turn w.1 t.1) t.2.val=w.2
    have same : chamberFlag (turn (g • w.1) (g • t.1)) (g • t.2.val)=chamberFlag (turn w.1 t.1) t.2.val := by
      classical
      unfold chamberFlag
      rw [correction g w.1 t.1 t.2]
    rw [same,changeBase,add_right_comm,add_left_inj]

omit [MulAction G V] [MulAction G W] [MulAction G I] in
theorem oriented_outer_separators_finite
    (old : ∀ x y : V,{w | parity w x≠parity w y}.Finite)
    (locallyFinite : ∀ i (x : C i),{w | x.val∈turn w i}.Finite)
    (x y : CollaredSites C) :
    (physicalSeparators (orientedOuterWallSign parity turn) x y).Finite := by
  have small := corrected_wall_separators_finite parity turn old locallyFinite x y
  have all : (physicalSeparators (correctedWallSide parity turn) x y ×ˢ (Set.univ : Set (ZMod 2))).Finite :=
    small.prod (Set.toFinite _)
  apply all.subset
  intro w h
  refine ⟨?_,Set.mem_univ _⟩
  have reads := h
  change (decide (correctedWallParity parity turn w.1 x=w.2))≠
    (decide (correctedWallParity parity turn w.1 y=w.2)) at reads
  change (decide (correctedWallParity parity turn w.1 x=1))≠
    (decide (correctedWallParity parity turn w.1 y=1))
  have key : ∀ a b c : ZMod 2,decide (a=c)≠decide (b=c) → decide (a=1)≠decide (b=1) := by decide
  exact key _ _ w.2 reads

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.oriented_outer_wall_sign_natural
#print axioms WellNestedWordProblem.Geometry.Walls.oriented_outer_separators_finite
