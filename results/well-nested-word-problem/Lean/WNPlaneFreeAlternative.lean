import WNPlaneFreeEmbedding
import WNPlaneMapComparison

/-! Every finitely generated image that is not virtually cyclic contains
an embedded nonabelian free group, under the torsion-finiteness step. -/
namespace WNPlane.MapDirections
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G T : Type} [Group F] [Group G] [Group.FG F]

theorem image_alternative (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : F→*G) :
    Group.IsVirtuallyCyclic f.range ∨ ∃g:FreeGroup Bool→*f.range,Function.Injective g := by
  classical
  by_cases small : Group.IsVirtuallyCyclic f.range
  · exact Or.inl small
  refine Or.inr ?_
  obtain ⟨v,hv⟩ := infinite_value tf m wp f small
  have av := (infinite_iff _).mpr hv
  obtain ⟨t,apart⟩ := moves_direction tf m wp f small (f v) av
  let u (i:Bool) := if i then t*v*t⁻¹ else v
  let a (i:Bool) := f (u i)
  have distinct : ¬Related (a false) (a true) := by simpa [a,u,map_conj,MullerSchupp.ParentCosets.E] using apart
  have inf (i:Bool) : InfiniteOrder (a i) := by
    cases i with
    | false => exact av
    | true => simpa [a,u,map_conj] using MullerSchupp.ParentCosets.infinite_conj (f t) av
  have sep (i j:Bool) (ne:i≠j) : ¬Related (a i) (a j) := by
    cases i <;> cases j
    · contradiction
    · exact distinct
    · exact fun h => distinct (MullerSchupp.ParentCosets.related_symm h)
    · contradiction
  obtain ⟨B,_,free⟩ := ShortCoset.free_embedding tf m wp a inf sep
  let g := FreeGroup.lift (fun i => f.rangeRestrict (u i)^B)
  have repr : f.range.subtype.comp g=FreeGroup.lift (fun i => a i^B) := by
    ext i
    simp [g,a,FreeGroup.lift_apply_of]
  have inj : Function.Injective (f.range.subtype.comp g) := repr ▸ free (fun _ => B) (fun _ => le_rfl)
  exact ⟨g,fun _ _ h => inj (congrArg Subtype.val h)⟩

#print axioms image_alternative
end WNPlane.MapDirections
