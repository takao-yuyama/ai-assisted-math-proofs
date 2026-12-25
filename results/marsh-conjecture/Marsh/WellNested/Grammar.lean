import WellNestedMCFG

namespace Marsh.MCFG

/-- The well-nested language predicate used by the indexed simulation. -/
abbrev IsWellNestedMCFL {α : Type*} (L : Set (List α)) : Prop :=
  WellNestedMCFG.IsWellNestedMCFL L

end Marsh.MCFG
