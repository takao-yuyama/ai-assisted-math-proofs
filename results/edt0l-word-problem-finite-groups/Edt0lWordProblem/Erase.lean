import Edt0lWordProblem.Definitions

namespace Edt0lWordProblem

variable {Y : Type*}

/-- Erase the markers from a decorated word. -/
def erase (s : List (Option Y)) : List Y := s.filterMap id

@[simp] lemma erase_nil : erase ([] : List (Option Y)) = [] := rfl
@[simp] lemma erase_none (s : List (Option Y)) : erase (none :: s) = erase s := rfl
@[simp] lemma erase_some (y : Y) (s : List (Option Y)) : erase (some y :: s) = y :: erase s := rfl
@[simp] lemma erase_append (s t : List (Option Y)) : erase (s ++ t) = erase s ++ erase t :=
  List.filterMap_append

end Edt0lWordProblem
