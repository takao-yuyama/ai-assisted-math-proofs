import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionUnusedCommutations

/-! The two ambient special charts of a boundary may have
different commuting pairs. Their union gives one Artin group
for the return quotient when no additional commutation is
needed in a path that actually occurs in the boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section

variable {L U : Type} {E F : L → L → Prop}
variable (X : Local E U) (Y : Local F U)
variable (same : ∀ a x y,X.edge a x y ↔ Y.edge a x y)

def commonBoundaryRelation (E F : L → L → Prop) (a b : L) : Prop := E a b ∨ F a b

def commonBoundaryLocal : Local (commonBoundaryRelation E F) U where
  edge := X.edge
  injective_edges := X.injective_edges
  corners a b ab := by
    rcases ab with left|right
    · exact X.corners a b left
    · have label (l : L) : X.edge l=Y.edge l := by
        funext x y
        exact propext (same l x y)
      rw [label,label]
      exact Y.corners a b right

abbrev toCommonBoundaryLeft : Artin E →* Artin (commonBoundaryRelation E F) :=
  Artin.reindex id (fun _ _ h=>Or.inl h)

abbrev toCommonBoundaryRight : Artin F →* Artin (commonBoundaryRelation E F) :=
  Artin.reindex id (fun _ _ h=>Or.inr h)

variable [Finite U]

private theorem transfer_subgroup_depth {A B C D : Type} [Group A] [Group B] [Group C] [Group D]
    (embedA : C →* A) (embedB : D →* B) (f : A →* B) (e : C ≃* D)
    (commutes : ∀ x,embedB (e x)=f (embedA x))
    (K : Subgroup B) (P : Subgroup C)
    (depth : K.comap embedB ≤ P.comap e.symm.toMonoidHom) :
    (K.comap f).comap embedA ≤ P := by
  intro x hx
  have read : embedB (e x) ∈ K := by
    rw [commutes]
    exact hx
  have out := depth (show e x ∈ K.comap embedB from read)
  change e.symm (e x)∈P at out
  rwa [e.symm_apply_apply] at out

set_option maxHeartbeats 320000 in
include same in
private theorem select_common_boundary_depth
    (left : ∀ (d e : L × Bool) {x y z : U},
      step X d.2 d.1 x y → step X e.2 e.1 y z →
      ArtinWords.link (commonBoundaryRelation E F) d.1 e.1 → ArtinWords.link E d.1 e.1)
    (right : ∀ (d e : L × Bool) {x y z : U},
      step Y d.2 d.1 x y → step Y e.2 e.1 y z →
      ArtinWords.link (commonBoundaryRelation E F) d.1 e.1 → ArtinWords.link F d.1 e.1)
    (o : U) (P : FiniteIndexNormalSubgroup (loops X o)) (Q : FiniteIndexNormalSubgroup (loops Y o)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin (commonBoundaryRelation E F)),
      let J := (finiteLiftedHom (commonBoundaryLocal X Y same) (QuotientGroup.mk' N.toSubgroup)).ker
      (J.comap (toCommonBoundaryLeft (E:=E) (F:=F))).comap (loops X o).subtype≤P.toSubgroup ∧
      (J.comap (toCommonBoundaryRight (E:=E) (F:=F))).comap (loops Y o).subtype≤Q.toSubgroup := by
  let Z := commonBoundaryLocal X Y same
  let leftInc (a b : L) (h : E a b) : commonBoundaryRelation E F a b := Or.inl h
  let rightInc (a b : L) (h : F a b) : commonBoundaryRelation E F a b := Or.inr h
  have leftLines (a : L) (x y : U) : X.edge a x y ↔ Z.edge a x y := Iff.rfl
  have rightLines (a : L) (x y : U) : Y.edge a x y ↔ Z.edge a x y := (same a x y).symm
  let i := expandedRelationLoopEquiv X Z leftInc leftLines left o
  let j := expandedRelationLoopEquiv Y Z rightInc rightLines right o
  let P' := P.comap i.symm.toMonoidHom
  let Q' := Q.comap j.symm.toMonoidHom
  obtain ⟨N,depth⟩ := WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.intrinsic_completion_refines_boundary_kernel Z o (P'⊓Q')
  let π := QuotientGroup.mk' N.toSubgroup
  have leftDeep : (finiteLiftedHom Z π).ker.comap (loops Z o).subtype ≤ P'.toSubgroup :=
    (show _ ≤ (P'⊓Q').toSubgroup from depth).trans inf_le_left
  have rightDeep : (finiteLiftedHom Z π).ker.comap (loops Z o).subtype ≤ Q'.toSubgroup :=
    (show _ ≤ (P'⊓Q').toSubgroup from depth).trans inf_le_right
  have label_i (g : loops X o) : (i g).val=Artin.reindex id leftInc g.val := rfl
  have label_j (g : loops Y o) : (j g).val=Artin.reindex id rightInc g.val := rfl
  have leftDepth := transfer_subgroup_depth (loops X o).subtype (loops Z o).subtype
    (Artin.reindex id leftInc) i label_i (finiteLiftedHom Z π).ker P.toSubgroup leftDeep
  have rightDepth := transfer_subgroup_depth (loops Y o).subtype (loops Z o).subtype
    (Artin.reindex id rightInc) j label_j (finiteLiftedHom Z π).ker Q.toSubgroup rightDeep
  exact ⟨N,leftDepth,rightDepth⟩

private theorem membership_matches_shared_image {S T U : Type} [Group S] [Group T] [Group U]
    (J : Subgroup U) (f : S→*U) (g : T→*U) (A : Subgroup S) (B : Subgroup T)
    (left : J.comap f=A) (right : J.comap g=B)
    (x : S) (y : T) (eq : f x=g y) : x∈A ↔ y∈B := by
  rw [←left,←right]
  change f x∈J ↔ g y∈J
  rw [eq]

set_option maxHeartbeats 340000 in
include same in
theorem common_boundary_completion_finite_quotient
    (left : ∀ (d e : L × Bool) {x y z : U},
      step X d.2 d.1 x y → step X e.2 e.1 y z →
      ArtinWords.link (commonBoundaryRelation E F) d.1 e.1 → ArtinWords.link E d.1 e.1)
    (right : ∀ (d e : L × Bool) {x y z : U},
      step Y d.2 d.1 x y → step Y e.2 e.1 y z →
      ArtinWords.link (commonBoundaryRelation E F) d.1 e.1 → ArtinWords.link F d.1 e.1)
    (o : U) (P : FiniteIndexNormalSubgroup (loops X o)) (Q : FiniteIndexNormalSubgroup (loops Y o)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin (commonBoundaryRelation E F)),
      let π := QuotientGroup.mk' N.toSubgroup
      let φ := toCommonBoundaryLeft (E:=E) (F:=F)
      let ψ := toCommonBoundaryRight (E:=E) (F:=F)
      let A := (finiteLiftedHom X (π.comp φ)).ker
      let B := (finiteLiftedHom Y (π.comp ψ)).ker
      A.comap (loops X o).subtype≤P.toSubgroup ∧ B.comap (loops Y o).subtype≤Q.toSubgroup ∧
        ∀ x y, φ x=ψ y → (x∈A ↔ y∈B) := by
  let Z := commonBoundaryLocal X Y same
  let f := toCommonBoundaryLeft (E:=E) (F:=F)
  let g := toCommonBoundaryRight (E:=E) (F:=F)
  have leftLines (a : L) (x y : U) : X.edge a x y ↔ Z.edge a x y := Iff.rfl
  have rightLines (a : L) (x y : U) : Y.edge a x y ↔ Z.edge a x y := (same a x y).symm
  obtain ⟨N,d₁,d₂⟩ := select_common_boundary_depth X Y same left right o P Q
  let π := QuotientGroup.mk' N.toSubgroup
  have leftReads := finite_completion_kernel_reindex X Z id (fun _ _ h=>Or.inl h) (.refl U) leftLines π
  have rightReads := finite_completion_kernel_reindex Y Z id (fun _ _ h=>Or.inr h) (.refl U) rightLines π
  change ((finiteLiftedHom Z π).ker.comap f).comap (loops X o).subtype≤_ at d₁
  change ((finiteLiftedHom Z π).ker.comap g).comap (loops Y o).subtype≤_ at d₂
  change (finiteLiftedHom Z π).ker.comap f=(finiteLiftedHom X (π.comp f)).ker at leftReads
  change (finiteLiftedHom Z π).ker.comap g=(finiteLiftedHom Y (π.comp g)).ker at rightReads
  rw [leftReads] at d₁
  rw [rightReads] at d₂
  exact ⟨N,d₁,d₂,membership_matches_shared_image _ f g _ _ leftReads rightReads⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.common_boundary_completion_finite_quotient
