import WellNestedWordProblem.MalnormalSpecialQuotients.ChamberVanKampen
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChamberCuts
import WellNestedWordProblem.MalnormalSpecialQuotients.AugmentedTerminal

/-! Every stage of the relative double-dot hierarchy is the
amalgamation of its two parity sides along their common cells.
The uncut augmented complex retracts onto the original covered
complex, and the last stage is the terminal face category. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
variable {L V I:Type} {E:L→L→Prop} {X:Local E V} (Z:I→Peripheral X)

def Stage (D:Finset (Hyperplane X)) (t:Mask X):={c:Cell Z // Cell.allowed Z D t c}

namespace Stage
variable {D:Finset (Hyperplane X)} {t:Mask X}
local instance instDecidableEqHyperplane : DecidableEq (Hyperplane X):=Classical.decEq _

instance instPreorder : Preorder (Stage Z D t) where
  le c d:=Cell.Face Z c.val d.val
  le_refl _:=Cell.Face.refl Z _
  le_trans _ _ _:=Cell.Face.trans Z

def side (a:Hyperplane X) (v:ZMod 2) (c:Stage Z D t) :=
  Cell.allowed Z (insert a D) (Function.update t a v) c.val

theorem glue {K:Type} [Group K] (a:Hyperplane X)
    (S:FreeGroupoid {c:Stage Z D t // side Z a 0 c}⥤SingleObj K)
    (T:FreeGroupoid {c:Stage Z D t // side Z a 1 c}⥤SingleObj K)
    (match_:Match (side Z a 0) (side Z a 1) (readOf S) (readOf T)) :
    ∃H:FreeGroupoid (Stage Z D t)⥤SingleObj K,
      Amalgamates (side Z a 0) (side Z a 1) S T H ∧
      ∀J,Amalgamates (side Z a 0) (side Z a 1) S T J →
        ∀{x y:FreeGroupoid (Stage Z D t)} (p:x⟶y),(J.map p:K)=H.map p := by
  apply pushout (C:=Stage Z D t) (side Z a 0) (side Z a 1) _ _ _ S T match_
  · intro x y h p; exact Cell.ascends Z h p
  · intro x y h p; exact Cell.ascends Z h p
  · exact fun c=>Cell.intermediate_union Z a c.val c.property

instance instPreorderCube : Preorder (Cube X) where
  le:=Cube.Face
  le_refl:=Cube.Face.refl
  le_trans _ _ _:=Cube.Face.trans

def project (c:Stage Z ∅ t) : Cube X:=match c.val with | .inl a=>a | .inr ⟨_,a⟩=>a.base

def original (c:Cube X) : Stage Z ∅ t:=⟨.inl c,∅,Finset.empty_subset _,fun _ h=>False.elim (Finset.notMem_empty _ h)⟩

theorem project_monotone : Monotone (project (t:=t) Z) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  change Cell.Face Z a b at h
  cases h with
  | black f=>exact f
  | attach _ f=>exact f
  | red _ f=>exact f.base

def uncut : FreeGroupoid (Stage Z ∅ t) ≌ FreeGroupoid (Cube X) := by
  apply ChamberPaths.twoMaps (project_monotone Z).functor (show Monotone (original (t:=t) Z) from fun _ _ h=>Cell.Face.black h).functor
  · rintro ⟨a,ha⟩
    cases a with
    | inl a=>exact Cell.Face.black (.refl _)
    | inr r=>exact Cell.Face.attach r.1 (.refl _)
  · exact fun _=>le_rfl

variable [Finite L] [Finite V]
local instance instFintypeHyperplane : Fintype (Hyperplane X):=Fintype.ofFinite _

def terminal (c:Stage Z Finset.univ t) : EndCells Z t:=match c with
  | ⟨.inl a,h⟩=>.inl ⟨a,(terminal_black Z t a).mp h⟩
  | ⟨.inr r,_⟩=>.inr r

def lastStage : EndCells Z t→Stage Z Finset.univ t
  | .inl a=>⟨.inl a.val,(terminal_black Z t a.val).mpr a.property⟩
  | .inr r=>⟨.inr r,trivial⟩

theorem terminal_cell (a:Stage Z Finset.univ t) : EndCells.cell Z t (terminal Z a)=a.val := by rcases a with ⟨a|a,h⟩ <;> rfl
theorem last_cell (a:EndCells Z t) : (lastStage Z a).val=EndCells.cell Z t a:=by cases a <;> rfl

def terminalEquivalence : FreeGroupoid (Stage Z Finset.univ t) ≌ FreeGroupoid (EndCells Z t) := by
  apply ChamberPaths.twoMaps (show Monotone (terminal (t:=t) Z) from fun a b h=>by
    change Cell.Face Z (EndCells.cell Z t _) (EndCells.cell Z t _); rwa [terminal_cell,terminal_cell]).functor
    (show Monotone (lastStage (t:=t) Z) from fun a b h=>by
      change Cell.Face Z (lastStage Z a).val (lastStage Z b).val; rwa [last_cell,last_cell]).functor
  · rintro ⟨a|b,h⟩ <;> exact le_rfl
  · rintro (a|b) <;> exact le_rfl

#print axioms glue
#print axioms uncut
#print axioms terminalEquivalence
end Stage
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

