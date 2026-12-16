import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChambers
import Mathlib.Tactic.FinCases

/-! The two halves at one step meet exactly in peripheral cells
and the black cells which meet the hyperplane being cut. This is
the partly-cut-up elevation at that stage. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cell
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V I:Type} {E:L→L→Prop} {X:Local E V} (Z:I→Peripheral X)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotChamberCuts : DecidableEq (Hyperplane X):=Classical.decEq _

theorem two : ∀u:ZMod 2,u=0 ∨ u=1:=by decide
theorem flip : ∀u v:ZMod 2,u≠v→u+1=v:=by decide

theorem black_both {D:Finset (Hyperplane X)} {t:Mask X} {a:Hyperplane X} (fresh:a∉D)
    (C:Cube X) (parent:allowed Z D t (.inl C)) :
    (∀u:ZMod 2,allowed Z (insert a D) (Function.update t a u) (.inl C)) ↔ a∈C.axes := by
  classical
  constructor
  · intro all
    by_contra missing
    have forced (u:ZMod 2) : C.sheet a=u:=by
      obtain ⟨s,hs,eq⟩:=all u
      have off:a∉s:=fun h=>missing (hs h)
      have val:=eq a (Finset.mem_insert_self ..)
      simpa [Cube.corner,bits,off,Pi.add_apply] using val
    exact (zero_ne_one (α:=ZMod 2)) ((forced 0).symm.trans (forced 1))
  · intro ha u
    obtain ⟨s,hs,eq⟩:=parent
    by_cases zero_:C.sheet a=u
    · refine ⟨s.erase a,(Finset.erase_subset ..).trans hs,?_⟩
      intro b h
      by_cases same:b=a
      · subst b; simp [Cube.corner,bits,Pi.add_apply,zero_]
      · have val:=eq b ((Finset.mem_insert.mp h).resolve_left same)
        simpa [Cube.corner,bits,Pi.add_apply,same] using val
    · refine ⟨insert a s,Finset.insert_subset ha hs,?_⟩
      intro b h
      by_cases same:b=a
      · subst b; simpa [Cube.corner,bits,Pi.add_apply] using flip _ _ zero_
      · have val:=eq b ((Finset.mem_insert.mp h).resolve_left same)
        simpa [Cube.corner,bits,Pi.add_apply,same] using val

def meets (a:Hyperplane X) : Cell Z→Prop
  | .inl C=>a∈C.axes
  | .inr _=>True

theorem intermediate_intersection {D:Finset (Hyperplane X)} {t:Mask X} {a:Hyperplane X}
    (fresh:a∉D) (c:Cell Z) (p:allowed Z D t c) :
    (allowed Z (insert a D) (Function.update t a 0) c ∧ allowed Z (insert a D) (Function.update t a 1) c) ↔ meets Z a c := by
  cases c with
  | inr=>exact ⟨fun _=>trivial,fun _=>⟨trivial,trivial⟩⟩
  | inl C=>
    have criterion:=black_both Z fresh C p
    exact ⟨fun h=>criterion.mp (fun u=>(two u).elim (fun e=>e ▸ h.1) (fun e=>e ▸ h.2)),
      fun h=>⟨criterion.mpr h 0,criterion.mpr h 1⟩⟩

theorem intermediate_union {D:Finset (Hyperplane X)} {t:Mask X} (a:Hyperplane X) (c:Cell Z) (p:allowed Z D t c) :
    allowed Z (insert a D) (Function.update t a 0) c ∨ allowed Z (insert a D) (Function.update t a 1) c := by
  obtain ⟨u,h⟩:=split Z D t a c p
  rcases two u with rfl|rfl
  · exact .inl h
  · exact .inr h

#print axioms intermediate_intersection
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cell

