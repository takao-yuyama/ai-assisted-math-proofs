import WellNestedWordProblem.MalnormalSpecialQuotients.DeckActionsByHom
import WellNestedWordProblem.MalnormalSpecialQuotients.PromoteBasedCore

/-! Induction on the number of based carriers. First connect
the intersections inside the first carrier. Then retain its
amalgam with the old core while connecting the tail family. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {G L V : Type} [Group G] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (o : V) (f : G→*loops X o)

private theorem carrier_intersection_has_bank
    {G W : Type} [Group G] [MulAction G W]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h) (A B : Set W)
    (bankA : HasOrbitBank (MulAction.stabilizer G A) A) (bankB : HasOrbitBank (MulAction.stabilizer G B) B) :
    HasOrbitBank (MulAction.stabilizer G (A∩B)) (A∩B) := by
  obtain ⟨I,fI,u,readA⟩ := bankA
  obtain ⟨J,fJ,v,readB⟩ := bankB
  let _ : Finite I := fI
  let _ : Finite J := fJ
  let P := MulAction.stabilizer G A
  let Q := MulAction.stabilizer G B
  obtain ⟨K,fK,w,read⟩ := finite_bank_of_two_carrier_intersection free P Q u v
  have small : HasOrbitBank (P⊓Q) (A∩B) := ⟨K,fK,w,by rwa [readA,readB] at read⟩
  have within : P⊓Q≤MulAction.stabilizer G (A∩B) := by
    intro g hg
    have a : g • A=A := hg.1
    have b : g • B=B := hg.2
    have a' : g⁻¹ • A=A := P.inv_mem hg.1
    have b' : g⁻¹ • B=B := Q.inv_mem hg.2
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨a ▸ Set.smul_mem_smul_set hx.1,b ▸ Set.smul_mem_smul_set hx.2⟩
    · intro x hx
      exact ⟨g⁻¹ • x,⟨a' ▸ Set.smul_mem_smul_set hx.1,b' ▸ Set.smul_mem_smul_set hx.2⟩,
        smul_inv_smul _ _⟩
  apply enlarge_orbit_bank_group within ?_ small
  intro g hg x hx
  exact (show g • (A∩B)=A∩B from hg) ▸ Set.smul_mem_smul_set hx

theorem exact_based_intersections_of_prepared_family
    (injective : Function.Injective f)
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C) (b : sites X o) (n : ℕ) :
    letI := deckActionByHom X o f
    ConvexCarrierProductSeparable (G := G) (metric X o) →
    ∀ (B : Fin n→Set (sites X o)) (P : Set (sites X o)) (N : Subgroup G), N.FiniteIndex →
      (∀ i, b∈B i) → b∈P → (∀ i, Convex (metric X o) (B i)) → Convex (metric X o) P →
      (∀ i, HasOrbitBank (MulAction.stabilizer G (B i)) (B i)) →
      HasOrbitBank (MulAction.stabilizer G P) P →
      EmbeddedCarrierInCover (metric X o) N P 1 →
      PreparedSubfamilies (metric X o) B N (2*paddedAmalgamEmbeddingRadius L C 1)
        (paddedAmalgamPieceRadius L C 1) →
      (∀ (x : sites X o) (g : G), g∈N → (metric X o).d x (g • x)≤2 → g • x=x) →
      ExactOrbitIntersectionsAlong N P B →
      ∃ K : Subgroup G, K.FiniteIndex ∧ K≤N ∧ MulAction.stabilizer G P⊓N≤K ∧
        ExactOrbitIntersections K B := by
  let _ := deckActionByHom X o f
  intro sep
  let D := metric X o
  let R := paddedAmalgamPieceRadius L C 1
  let M := 2*paddedAmalgamEmbeddingRadius L C 1
  have free := deck_action_by_hom_free X o f injective
  have iso := deck_action_by_hom_isometric X o f
  have proper := developed_metric_proper X o
  induction n with
  | zero =>
    intro B P N idx _ _ _ _ _ _ _ _ _ _
    refine ⟨N,idx,le_rfl,inf_le_right,?_⟩
    let _ := MulAction.compHom (sites X o) N.subtype
    let z := vertex (V := sites X o) N
    intro J
    have empty {W : Type} (F : Fin 0→Set W) : carrierIntersection F J=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iInter.mpr (fun j => Fin.elim0 j.val)
    change carrierIntersection (fun i => z '' B i) J=z '' carrierIntersection B J
    rw [empty,empty]
    symm
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := (show Function.Surjective z from Quotient.mk_surjective) x
    exact ⟨y,Set.mem_univ _,rfl⟩
  | succ n ih =>
    intro B P N idx bB bP cvB cvP bankB bankP coreSafety prepared displacement coreExact
    let _ : N.FiniteIndex := idx
    let A := B 0
    let Tail := B ∘ Fin.succ
    let Head := fun i : Fin n => A∩Tail i
    let P₀ := MulAction.stabilizer G P⊓N
    let Q (i : Fin (n+1)) := MulAction.stabilizer G (B i)⊓N
    have bankP₀ : HasOrbitBank P₀ P := restrict_orbit_bank_group _ N _ bankP
    have eachBank (i : Fin (n+1)) : HasOrbitBank (Q i) (B i) :=
      restrict_orbit_bank_group _ N _ (bankB i)
    have selfSep := sep P P P₀ P₀ ⟨b,bP⟩ ⟨b,bP⟩ cvP cvP bankP₀ bankP₀
    have pairSep (i : Fin (n+1)) :=
      sep P (B i) P₀ (Q i) ⟨b,bP⟩ ⟨b,bB i⟩ cvP (cvB i) bankP₀ (eachBank i)
    obtain ⟨N₁,i₁,keep₁,below₁,tests,contact,_⟩ :=
      refine_cover_around_fixed_core iso proper free P P₀ B Q bankP₀ eachBank
        (fun i => ⟨b,bP,bB i⟩) selfSep pairSep M R N inf_le_right
    have embedP (g : G) (hg : g∈N) (x : sites X o) (hx : x∈P) (moved : g • x∈P) :
        g∈MulAction.stabilizer G P := coreSafety g hg _ moved x hx ((D.refl _).le.trans (Nat.zero_le _))
    have relative₁ := coreExact.refine below₁ keep₁ embedP
    have bankHead (i : Fin n) : HasOrbitBank (MulAction.stabilizer G (Head i)) (Head i) :=
      carrier_intersection_has_bank free A (Tail i) (bankB 0) (bankB i.succ)
    have cvHead (i : Fin n) : Convex D (Head i) :=
      fun x hx y hy w on => ⟨cvB 0 x hx.1 y hy.1 w on,cvB i.succ x hx.2 y hy.2 w on⟩
    have headPrep : PreparedSubfamilies D Head N₁ M R :=
      (prepared.refine below₁).intersect_with_head 0 Fin.succ
    have firstExact : ExactOrbitIntersectionsAlong N₁ P Head :=
      relative₁.intersect_with_head 0 Fin.succ
    obtain ⟨N₂,i₂,below₂,keep₂,headExact⟩ := ih Head P N₁ i₁
      (fun i => ⟨bB 0,bB i.succ⟩) bP cvHead cvP bankHead bankP
      (fun g hg x hx y hy near => coreSafety g (below₁ hg) x hx y hy near)
      headPrep (fun x g hg near => displacement x g (below₁ hg) near) firstExact
    let _ : N₂.FiniteIndex := i₂
    have bothBelow : N₂≤N := below₂.trans below₁
    have bothKeep : P₀≤N₂ := fun _ hg => keep₂ ⟨hg.1,keep₁ hg⟩
    have relative₂ := coreExact.refine bothBelow bothKeep embedP
    have safeDeep : EmbeddedCarrierInCover (metric X o) N₂ P M := by
      intro g hg x hx y hy near
      exact (tests g (below₂ hg) x hx y hy near).1
    obtain ⟨N₃,i₃,below₃,T,bT,cvT,bankT,above,shortT,nextCore,headAlong⟩ :=
      promote_exact_based_core X o f injective C hyp P B cvP cvB b bP bB N₂
        sep bankP bankB safeDeep (prepared.refine bothBelow)
        (fun x g hg near => displacement x g (bothBelow hg) near)
        (fun i g hg hit => contact i g (below₂ hg) hit) relative₂ headExact
    have latestBelow := below₃.trans bothBelow
    have tailPrep : PreparedSubfamilies D Tail N₃ M R :=
      (prepared.refine latestBelow).reindex Fin.succ
    obtain ⟨K,fK,belowK,keepT,tailExact⟩ := ih Tail T N₃ i₃
      (fun i => bB i.succ) bT (fun i => cvB i.succ) cvT (fun i => bankB i.succ) bankT
      shortT tailPrep (fun x g hg near => displacement x g (latestBelow hg) near) nextCore
    have keepOld : P₀≤K := by
      intro g hg
      have gH : g∈carrierJoin P A N₂ :=
        (show MulAction.stabilizer G P⊓N₂≤carrierJoin P A N₂ from le_sup_left) ⟨hg.1,bothKeep hg⟩
      exact keepT (above gH)
    have keepHead : MulAction.stabilizer G A⊓N₃≤K := by
      intro g hg
      have gH : g∈carrierJoin P A N₂ :=
        (show MulAction.stabilizer G A⊓N₂≤carrierJoin P A N₂ from le_sup_right) ⟨hg.1,below₃ hg.2⟩
      exact keepT (above gH)
    have embedA (g : G) (hg : g∈N₃) (x : sites X o) (hx : x∈A) (moved : g • x∈A) :
        g∈MulAction.stabilizer G A := by
      have ready := prepared.short {0,0} ⟨0,Set.mem_insert _ _⟩ g (latestBelow hg)
      rw [carrier_intersection_of_pair,Set.inter_self] at ready
      exact ready _ moved x hx ((D.refl _).le.trans (Nat.zero_le _))
    exact ⟨K,fK,belowK.trans latestBelow,keepOld,
      exact_fin_family_of_head_and_tail B tailExact (headAlong.refine belowK keepHead embedA)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.exact_based_intersections_of_prepared_family
