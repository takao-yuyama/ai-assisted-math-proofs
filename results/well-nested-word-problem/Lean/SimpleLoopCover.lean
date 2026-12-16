import GrammarDifferences

/-! Reduction of a group word problem to its vertex-simple closed paths.
A proper nonempty closed subpath can be deleted, then reinserted. -/
namespace WellNestedWordProblem.SimpleLoopCover
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read read_append)
variable {G T : Type} [GroupLaw G] (ev : T → G)
local notation "𝟙" => GroupLaw.one

def Primitive (w : List T) : Prop :=
  w ≠ [] ∧ read ev w=𝟙 ∧ ∀ p u q, w=p++u++q → u ≠ [] → u.length<w.length → read ev u≠𝟙

inductive InsertHull (L : List T → Prop) : List T → Prop where
  | nil : InsertHull L []
  | base : L w → InsertHull L w
  | insert {p u q : List T} : InsertHull L (p++q) → InsertHull L u → InsertHull L (p++u++q)

theorem segment_closed_iff (p u : List T) : read ev (p++u)=read ev p ↔ read ev u=𝟙 := by
  rw [read_append]
  constructor
  · intro eq
    have c := congrArg (GroupLaw.mul (GroupLaw.inv (read ev p))) eq
    simpa only [← GroupLaw.assoc,GroupLaw.inv_mul,GroupLaw.one_mul] using c
  · intro eq
    rw [eq,GroupLaw.mul_one]

theorem hull_sound {L : List T → Prop} (sound : ∀ w, L w → read ev w=𝟙)
    {w : List T} (der : InsertHull L w) : read ev w=𝟙 := by
  induction der with
  | nil => rfl
  | base h => exact sound _ h
  | insert _ _ ih jh =>
    simp only [read_append,jh,GroupLaw.mul_one]
    simpa only [read_append] using ih

theorem hull_complete {L : List T → Prop} (covers : ∀ w, Primitive ev w → L w)
    (w : List T) (closed : read ev w=𝟙) : InsertHull L w := by
  classical
  by_cases empty : w=[]
  · subst w; exact .nil
  by_cases simple : Primitive ev w
  · exact .base (covers w simple)
  have split : ∃ p u q, w=p++u++q ∧ u≠[] ∧ u.length<w.length ∧ read ev u=𝟙 := by
    apply Classical.byContradiction
    intro no
    apply simple
    refine ⟨empty,closed,?_⟩
    exact fun p u q whole nonempty short zero => no ⟨p,u,q,whole,nonempty,short,zero⟩
  obtain ⟨p,u,q,whole,positive,short,zero⟩ := split
  have less : (p++q).length < w.length := by
    rw [whole]
    have nz : 0 < u.length := List.length_pos_iff.mpr positive
    simp only [List.length_append]; omega
  have outer : read ev (p++q)=𝟙 := by simpa only [whole,read_append,zero,GroupLaw.mul_one] using closed
  rw [whole]
  exact .insert (hull_complete covers (p++q) outer) (hull_complete covers u zero)
termination_by w.length
decreasing_by all_goals assumption

theorem hull_iff {L : List T → Prop} (sound : ∀ w, L w → read ev w=𝟙)
    (covers : ∀ w, Primitive ev w → L w) (w : List T) :
    InsertHull L w ↔ read ev w=𝟙 := ⟨hull_sound ev sound,hull_complete ev covers w⟩

end WellNestedWordProblem.SimpleLoopCover
