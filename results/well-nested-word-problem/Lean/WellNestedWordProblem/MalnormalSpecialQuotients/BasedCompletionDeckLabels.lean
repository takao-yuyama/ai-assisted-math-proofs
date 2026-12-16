import WellNestedWordProblem.MalnormalSpecialQuotients.SupportedCarrierPaths
import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredProjectionRetraction
import WellNestedWordProblem.MalnormalSpecialQuotients.SeparatedWallContacts

/-! The refined Artin label of a boundary conjugate in a based
cover is itself conjugate to a word supported on that elevation's
ambient wall labels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {L V Q : Type} [Finite L] [Finite V] [Group Q] {E : L→L→Prop}
variable (X : Local E V) (o : V) (J : Subgroup (Artin E)) [J.FiniteIndex]
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTBasedCompletionDeckLabels : MulAction (loops X o) (sites X o) := Development.deck X o

omit [Finite L] [Finite V] [J.FiniteIndex] in
def basedDeckLoops : basedDeck X o J→*loops (basedModel X J) (o,cosetSheetBase J) where
  toFun g := ⟨g.val.val,by
    change g.val.val∈loops (actionCover X (Artin E⧸J)) (o,cosetSheetBase J)
    rw [action_cover_loops,base_coset_stabilizer J]
    exact ⟨g.val.property,g.property⟩⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

def basedRefinedDeckLabel : basedDeck X o J→*Artin (adj (basedModel X J)) :=
  (loops (refined (basedModel X J)) (o,cosetSheetBase J)).subtype.comp
    ((refinedEquiv (basedModel X J) (o,cosetSheetBase J)).symm.toMonoidHom.comp (basedDeckLoops X o J))

theorem original_label_of_based_refined_deck_label (g : basedDeck X o J) :
    labelHom (basedModel X J) (basedRefinedDeckLabel X o J g)=g.val.val :=
  congrArg Subtype.val ((refinedEquiv (basedModel X J) (o,cosetSheetBase J)).apply_symm_apply
    (basedDeckLoops X o J g))

theorem based_refined_deck_label_unique (g : basedDeck X o J) (u : Artin (adj (basedModel X J)))
    (path : Path (refined (basedModel X J)) (o,cosetSheetBase J) u (o,cosetSheetBase J))
    (read : labelHom (basedModel X J) u=g.val.val) : basedRefinedDeckLabel X o J g=u := by
  let Y := basedModel X J
  let z := (o,cosetSheetBase J)
  let e := refinedEquiv Y z
  let r : loops (refined Y) z := ⟨u,path⟩
  change (e.symm (basedDeckLoops X o J g)).val=r.val
  apply congrArg Subtype.val
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  exact read.symm

theorem based_refined_conjugate_of_supported_boundary
    (ir : ∀ a, ¬E a a) (B : Set (sites X o)) (cv : Convex (metric X o) B)
    (b : sites X o) (hb : b∈B)
    (g x : loops X o) (inside : x∈MulAction.stabilizer (loops X o) B)
    (closed : g*x*g⁻¹∈basedDeck X o J) :
    ∃ u v : Artin (adj (basedModel X J)),
      basedRefinedDeckLabel X o J ⟨g*x*g⁻¹,closed⟩=u*v*u⁻¹ ∧
      v∈Artin.inducedSubgroup (adj (basedModel X J)) (·∈actionCarrierWalls X o (cosetSheetBase J) (g • B)) := by
  let _ : Fintype L := Fintype.ofFinite L
  let Y := basedModel X J
  let s := cosetSheetBase J
  let b₁ : sites X o := g • b
  let b₂ : sites X o := g • (x • b)
  have in₁ : b₁∈g • B := Set.smul_mem_smul_set hb
  have in₂ : b₂∈g • B := Set.smul_mem_smul_set
    ((show x • B=B from inside) ▸ Set.smul_mem_smul_set hb)
  have eq : (g*x*g⁻¹) • b₁=b₂ := by
    dsimp only [b₁,b₂]
    rw [mul_smul,mul_smul,inv_smul_smul]
  have same : actionPoint X o s b₂=actionPoint X o s b₁ :=
    (coset_action_point_eq X o J b₂ b₁).mpr ⟨g*x*g⁻¹,closed,eq⟩
  obtain ⟨u,front,readU⟩ := refined_path Y (Canonical.cover_path (reaches X o b₁) s)
  obtain ⟨v,centre,readV,keep⟩ := supported_refined_path_in_convex_carrier
    X o s ir (g • B) (convex_translate_carrier X o B cv g) b₁ b₂ in₁ in₂
  have mid : Path (refined Y) (actionPoint X o s b₁) v (actionPoint X o s b₁) :=
    Eq.mp (congrArg (fun t => Path (refined Y) (actionPoint X o s b₁) v t) same) centre
  have loop : Path (refined Y) (o,s) (u*v*u⁻¹) (o,s) :=
    (front.append mid).append front.reverse
  have read : labelHom Y (u*v*u⁻¹)=(g*x*g⁻¹).val := by
    rw [map_mul,map_mul,map_inv,readU,readV]
    change (g.val*b.val)*((g.val*b.val)⁻¹*(g.val*(x.val*b.val)))*(g.val*b.val)⁻¹ =
      g.val*x.val*g.val⁻¹
    group
  exact ⟨u,v,based_refined_deck_label_unique X o J ⟨g*x*g⁻¹,closed⟩ _ loop read,keep⟩

variable {A : Set (sites X o)} (P : PreferredBasedCarrierModel X o J A)

theorem completion_does_not_shrink_other_boundary
    (ir : ∀ a, ¬E a a) (B : Set (sites X o)) (cvB : Convex (metric X o) B)
    (b : sites X o) (hb : b∈B)
    (π : Artin (adj (basedModel X J))→*Q)
    (g x : loops X o) (inside : x∈MulAction.stabilizer (loops X o) B)
    (closed : g*x*g⁻¹∈basedDeck X o J)
    (vanishes : ∀ y∈A, ∀ H : Subgroup (Artin E),
      (∀ h∈H, (∃ z∈A, z.val=y.val*h) ∧
        Path (CutLocal.cut (basedModel X J) (actionCarrierWalls X o (cosetSheetBase J) (g • B))ᶜ)
          (actionPoint X o (cosetSheetBase J) y) h (actionPoint X o (cosetSheetBase J) y)) → H=⊥) :
    letI : Finite P.model.W := P.finite
    let Z := preferredWallLabels X o J P
    let w := basedRefinedDeckLabel X o J ⟨g*x*g⁻¹,closed⟩
    w∈(actionHom Z.Y).ker → w∈(finiteLiftedHom Z.Y π).ker := by
  let _ : Finite P.model.W := P.finite
  dsimp only
  obtain ⟨u,v,read,support⟩ := based_refined_conjugate_of_supported_boundary X o J ir B cvB b hb g x inside closed
  rw [read]
  exact finite_completion_kernel_of_trivial_preferred_projection X o J P _ vanishes π u v support

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.completion_does_not_shrink_other_boundary
