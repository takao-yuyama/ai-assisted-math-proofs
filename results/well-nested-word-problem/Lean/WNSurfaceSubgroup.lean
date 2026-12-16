import WNStandardGrammar
import SurfaceMCFGNoSurface
import MonoidWordMarking

/-! A finitely generated ambient group with a multiple context-free word
problem does not contain the presented group of any closed orientable surface
of genus at least two. No assumption about the subgroup's generators being
letters of the ambient marking is needed. -/

namespace WellNestedWordProblem.SurfaceSubgroup
open WellNestedWordProblem.SurfaceMCFG WellNestedWordProblem.SurfaceMCFG.Cayley
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)
local notation "𝟙" => GroupLaw.one

private theorem letter_nonunit {g : Nat} (s : Letter g) : vertex [s] ≠ 𝟙 := by
  intro h
  have null : Null [s] := @Quotient.exact _ (congruence g) [s] [] h
  have ⟨hx,hy,_⟩ := null_trace null (fun _ => 1)
  cases s with
  | a i b => cases b <;> simp [trace,step,signed] at hx
  | b i b => cases b <;> simp [trace,step,signed] at hy

theorem no_embedding_of_mcfg {G T : Type} [GroupLaw G] {ev : T → G}
    (mark : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (grammar : WellNestedWordProblem.ThreeTree.Standard.HasMCFG (fun w => read ev w = 𝟙))
    (g : Nat) (large : 2 ≤ g) (hom : MullerSchupp.CenterGeometry.Hom (Vertex g) G) :
    ¬ Function.Injective hom.map := by
  intro inj
  choose spell correct using fun s : Letter g => mark.generates (hom.map (vertex [s]))
  have ne (s) : spell s ≠ [] := by
    intro empty
    have eq := correct s
    rw [empty] at eq
    exact letter_nonunit s (inj (eq.symm.trans hom.unit.symm))
  let s : Letter g := .a ⟨0,by omega⟩ true
  obtain ⟨k,grammar'⟩ := at_of_standard ((spell s).head (ne s)) grammar
  have pulled := Inverse.inverse_nonempty grammar' mark.letters (letters g)
    mark.all all_letters spell ne
  have sound (w : Word g) : read ev (w.flatMap spell) = hom.map (vertex w) := by
    induction w with
    | nil => exact hom.unit.symm
    | cons a ws ih =>
      rw [List.flatMap_cons, MullerSchupp.GrammarDifferences.read_append, correct, ih, ← hom.mult]
      rfl
  have lang : (fun w : Word g => read ev (w.flatMap spell) = 𝟙) = @Null g := by
    funext w
    apply propext
    rw [sound, ← hom.unit]
    exact ⟨fun eq => @Quotient.exact _ (congruence g) w [] (inj eq),
      fun null => congrArg hom.map (@Quotient.sound _ (congruence g) w [] null)⟩
  exact Patches.no_surface_at g k large (lang ▸ pulled)

theorem no_embedding {G T : Type} [GroupLaw G] {ev : T → G}
    (mark : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (grammar : WellNestedMCFG.IsWellNestedMCFL {w | read ev w = 𝟙})
    (g : Nat) (large : 2 ≤ g) (hom : MullerSchupp.CenterGeometry.Hom (Vertex g) G) :
    ¬ Function.Injective hom.map :=
  no_embedding_of_mcfg mark (WellNestedWordProblem.StandardGrammar.standard_of_wellNested grammar) g large hom

#print axioms no_embedding

end WellNestedWordProblem.SurfaceSubgroup
