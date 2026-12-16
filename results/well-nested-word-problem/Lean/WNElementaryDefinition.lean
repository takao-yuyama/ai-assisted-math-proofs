import WNElementaryClosure

/-! Day's smallest class defined by the four closure operations, and the
classification for that definition. -/
namespace WellNestedWordProblem.ElementaryAmenable

structure DayClosed (P : (A : Type) → [Group A] → Prop) : Prop where
  finite (A : Type) [Group A] [Finite A] : P A
  abelian (A : Type) [Group A] [IsMulCommutative A] : P A
  subgroup {A B : Type} [Group A] [Group B] (f : A→*B) : Function.Injective f → P B → P A
  quotient {A B : Type} [Group A] [Group B] (f : A→*B) : Function.Surjective f → P A → P B
  extension {A B : Type} [Group A] [Group B] (f : A→*B) : Function.Surjective f → P f.ker → P B → P A
  directedUnion {A : Type} [Group A] (S : Set (Subgroup A)) :
    (∀H∈S,∀K∈S,∃L∈S,H≤L ∧ K≤L) → (∀ x : A,∃H∈S,x∈H) → (∀H∈S,P H) → P A

def ElementaryAmenable (A : Type) [Group A] : Prop := ∀ P, DayClosed P → P A

theorem standard_iff (A : Type) [Group A] : ElementaryAmenable A ↔ Elementary A := by
  constructor
  · intro member
    apply member (P:=@Elementary)
    exact ⟨Elementary.finite,Elementary.abelian,fun f inj e => embedding e f inj,
      fun f sur e => quotient e f sur,Elementary.extension,directed_union⟩
  · intro e P pc
    induction e with
    | finite => exact pc.finite _
    | abelian => exact pc.abelian _
    | extension f sur _ _ hk hq => exact pc.extension f sur hk hq
    | @localPieces G grp pieces ih =>
      apply pc.directedUnion {J : Subgroup G | J.FG}
      · exact fun H fgH K fgK => ⟨H⊔K,fgH.sup fgK,le_sup_left,le_sup_right⟩
      · intro x
        let K := Subgroup.closure ({x} : Set G)
        exact ⟨K,⟨{x},by simp [K]⟩,Subgroup.subset_closure (by simp)⟩
      · exact ih

attribute [local instance] WNPlane.projectInstance

theorem day_classification {G T : Type} [Group G] {ev : T→G} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (elementary : ElementaryAmenable G) :
    (WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1} ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) ∧
    (WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1} ↔ Group.IsVirtuallyCyclic G) :=
  classification m ((standard_iff G).mp elementary)

#print axioms standard_iff
#print axioms day_classification
end WellNestedWordProblem.ElementaryAmenable
