import ParentCosets
import HeadRuleLayout

/-! Choose one model commensurator per conjugacy class and realize all
coordinates as a single right action on a tagged disjoint union of cosets. -/

namespace TreeAdjoiningLanguages.CosetAtlas

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets

variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one
local prefix:max "ι" => GroupLaw.inv
attribute [local simp] GroupLaw.one_mul GroupLaw.mul_one GroupLaw.mul_inv GroupLaw.inv_mul
  MullerSchupp.ParentCosets.conj_one MullerSchupp.ParentCosets.one_conj

abbrev Axis (G : Type) [GroupLaw G] := {a : G // InfiniteOrder a}

def Orbit (a b : Axis G) : Prop := ∃ g : G, Related (conj g a.val) b.val

def orbitSetoid (G : Type) [GroupLaw G] : Setoid (Axis G) where
  r := Orbit
  iseqv := {
    refl := fun a => ⟨𝟙, by simpa using related_refl a.val⟩
    symm := by
      rintro a b ⟨g, line⟩
      refine ⟨ι g, ?_⟩
      simpa only [← conj_comp, GroupLaw.inv_mul, one_conj] using related_conj (ι g) (related_symm line)
    trans := by
      rintro a b c ⟨g, ab⟩ ⟨f, bc⟩
      exact ⟨f ⋆ g, by simpa only [conj_comp] using related_trans (related_conj f ab) bc⟩ }

abbrev Block (G : Type) [GroupLaw G] := Quotient (orbitSetoid G)

def blockOf (a : Axis G) : Block G := Quotient.mk _ a
noncomputable def model (b : Block G) : Axis G := Classical.choose (Quotient.exists_rep b)

theorem frame_exists (a : Axis G) : ∃ g : G, Related (conj g (model (blockOf a)).val) a.val :=
  Quotient.exact (Classical.choose_spec (Quotient.exists_rep (blockOf a)))

noncomputable def frame (a : Axis G) : G := Classical.choose (frame_exists a)

theorem frame_line (a : Axis G) : Related (conj (frame a) (model (blockOf a)).val) a.val :=
  Classical.choose_spec (frame_exists a)

theorem frame_membership (a : Axis G) (x : G) :
    E a.val x ↔ E (model (blockOf a)).val (conj (ι (frame a)) x) := by
  have aligned := (e_iff_of_related (frame_line a) x).symm
  have undo := (e_conj_iff (frame a) (model (blockOf a)).val (conj (ι (frame a)) x))
  simp only [← conj_comp, GroupLaw.mul_inv, one_conj] at undo
  exact aligned.trans undo

theorem same_block {a b : Axis G} {R : G} (h : Related (conj R a.val) b.val) :
    blockOf a = blockOf b := Quotient.sound (show Orbit a b from ⟨R,h⟩)

private theorem inv_inv (a : G) : ι (ι a) = a := by
  calc ι (ι a) = ι (ι a) ⋆ (ι a ⋆ a) := by simp
       _ = a := by rw [← GroupLaw.assoc]; simp

private theorem mul_inv_rev (a b : G) : ι (a ⋆ b) = ι b ⋆ ι a := by
  have h : (a ⋆ b) ⋆ (ι b ⋆ ι a) = 𝟙 := by
    rw [← GroupLaw.assoc (a ⋆ b), GroupLaw.assoc a b]; simp
  calc ι (a ⋆ b) = ι (a ⋆ b) ⋆ ((a ⋆ b) ⋆ (ι b ⋆ ι a)) := by rw [h]; simp
       _ = ι b ⋆ ι a := by rw [← GroupLaw.assoc]; simp

attribute [local simp] inv_inv mul_inv_rev

def labelSetoid (G : Type) [GroupLaw G] : Setoid (Block G × G) where
  r p q := p.1 = q.1 ∧ CosetEq (model p.1).val p.2 q.2
  iseqv := {
    refl := by
      rintro ⟨b,p⟩
      exact ⟨rfl, by simpa [CosetEq] using (show E (model b).val 𝟙 from (commensurator (model b).val).one)⟩
    symm := by
      rintro ⟨b,p⟩ ⟨c,q⟩ ⟨rfl, same⟩
      have rev := (commensurator (model b).val).inv same
      change E _ (ι (p ⋆ ι q)) at rev
      exact ⟨rfl, by simpa [CosetEq] using rev⟩
    trans := by
      rintro ⟨b,p⟩ ⟨c,q⟩ ⟨d,r⟩ ⟨rfl, first⟩ ⟨rfl, second⟩
      have both := (commensurator (model b).val).mul first second
      change E _ ((p ⋆ ι q) ⋆ (q ⋆ ι r)) at both
      have cancel : (p ⋆ ι q) ⋆ (q ⋆ ι r) = p ⋆ ι r := by
        rw [GroupLaw.assoc, ← GroupLaw.assoc (ι q)]; simp
      exact ⟨rfl, by rwa [cancel] at both⟩ }

abbrev State (G : Type) [GroupLaw G] := Quotient (labelSetoid G)

def tag (b : Block G) (p : G) : State G := Quotient.mk _ (b,p)

theorem tag_eq {b c : Block G} {p q : G} : tag b p = tag c q ↔ b = c ∧ CosetEq (model b).val p q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := labelSetoid G) h⟩

def move (s : State G) (a : G) : State G :=
  Quotient.lift (fun p : Block G × G => tag p.1 (p.2 ⋆ a))
    (by
      rintro ⟨b,p⟩ ⟨c,q⟩ ⟨rfl,same⟩
      exact tag_eq.mpr ⟨rfl, (coset_right _ _ _ _).mpr same⟩) s

@[simp] theorem move_tag (b : Block G) (p x : G) : move (tag b p) x = tag b (p ⋆ x) := rfl

theorem move_one (s : State G) : move s 𝟙 = s := by
  refine Quotient.inductionOn s ?_
  rintro ⟨b,p⟩
  exact congrArg (tag b) (GroupLaw.mul_one p)

theorem move_mul (s : State G) (a b : G) : move s (a ⋆ b) = move (move s a) b := by
  refine Quotient.inductionOn s ?_
  rintro ⟨c,p⟩
  exact congrArg (tag c) (GroupLaw.assoc p a b).symm

def action {T : Type} (e : MullerSchupp.HeadSimulation.Evaluation T G) (oneEq : e.one = 𝟙) (mulEq : e.mul = GroupLaw.mul) :
    TreeAdjoiningLanguages.HeadRuleLayout.RightAction e (State G) where
  step := move
  one p := oneEq ▸ move_one p
  mul p a b := mulEq ▸ move_mul p a b

end TreeAdjoiningLanguages.CosetAtlas
