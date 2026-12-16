import ElementaryTAGStepComplete
import ElementaryTAGStepSound

namespace TreeAdjoiningWordProblem.ElementaryTAGSteps
open TreeAdjoiningLanguages.ElementaryTAG
variable {C I T : Type} {g : Grammar C I T}

/-- Equality of complete labeled output trees for an elementary initial or
auxiliary tree, before any projection to terminal yields. -/
theorem derived_iff {f} {e : Forest C I T f} {r : Raw C T} :
    Derived g e r ↔ ∃ z, Steps g (encode e) z ∧ Finished z r := by
  exact ⟨complete,fun ⟨_,path,fin⟩ => sound path fin⟩

def Language (g : Grammar C I T) (w : List T) : Prop :=
  ∃ t ∈ g.initial, t.root.cat=g.start ∧ ∃ z r, Steps g (encode (.node t.root t.children)) z ∧
    Finished z r ∧ r.front []=w

theorem language_iff (g : Grammar C I T) (w : List T) :
    Language g w ↔ TreeAdjoiningLanguages.ElementaryTAG.Language g w := by
  constructor
  · rintro ⟨t,mem,cat,_,r,path,fin,yield⟩
    exact ⟨t,mem,cat,r,sound path fin,yield⟩
  · rintro ⟨t,mem,cat,r,d,yield⟩
    obtain ⟨z,path,fin⟩ := complete d
    exact ⟨t,mem,cat,z,r,path,fin,yield⟩

def IsSequentialTAL (L : List T → Prop) : Prop :=
  ∃ (c i : Nat) (g : Grammar (Fin c) (Fin i) T), ∀ w, Language g w ↔ L w

theorem isSequentialTAL_iff_isTAL (L : List T → Prop) : IsSequentialTAL L ↔ IsTAL L := by
  constructor
  · rintro ⟨c,i,g,exact⟩
    exact ⟨c,i,g,fun w => (language_iff g w).symm.trans (exact w)⟩
  · rintro ⟨c,i,g,exact⟩
    exact ⟨c,i,g,fun w => (language_iff g w).trans (exact w)⟩

end TreeAdjoiningWordProblem.ElementaryTAGSteps
