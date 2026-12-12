import CesaroCFL.Grammar
import CesaroCFL.Mass

/-! Canonical decomposition of a word with one kind of parentheses and arbitrary labels.
The left summand gives closing brackets and the right summand gives opening brackets. -/

namespace CesaroCFL
namespace Brackets

open scoped ENNReal

variable {L R : Type}

inductive Balanced : List (L ⊕ R) → Prop
  | nil : Balanced []
  | pair (o : R) (c : L) {v w : List (L ⊕ R)} :
      Balanced v → Balanced w → Balanced (.inr o :: (v ++ .inl c :: w))

lemma Balanced.append {v w : List (L ⊕ R)} (hv : Balanced v) (hw : Balanced w) :
    Balanced (v ++ w) := by
  induction hv with
  | nil => exact hw
  | pair o c hv _ _ ih => simpa [List.append_assoc] using Balanced.pair o c hv ih

abbrev Dyck (L R : Type) := {w : List (L ⊕ R) // Balanced w}

def empty : Dyck L R := ⟨[], .nil⟩

def join (d e : Dyck L R) : Dyck L R := ⟨d.val ++ e.val, d.property.append e.property⟩

def pair (o : R) (d : Dyck L R) (c : L) (e : Dyck L R) : Dyck L R :=
  ⟨.inr o :: (d.val ++ .inl c :: e.val), .pair o c d.property e.property⟩

abbrev Parts (L R : Type) := List (Dyck L R × L) × Dyck L R × List (R × Dyck L R)

def pushBalanced (d : Dyck L R) : Parts L R → Parts L R
  | ([], e, os) => ([], join d e, os)
  | ((e, c) :: cs, m, os) => ((join d e, c) :: cs, m, os)

def partsCons : L ⊕ R → Parts L R → Parts L R
  | .inl c, (cs, d, os) => ((empty, c) :: cs, d, os)
  | .inr o, ([], d, os) => ([], empty, (o, d) :: os)
  | .inr o, ((d, c) :: cs, e, os) => pushBalanced (pair o d c empty) (cs, e, os)

def split : List (L ⊕ R) → Parts L R
  | [] => ([], empty, [])
  | a :: w => partsCons a (split w)

@[simp] lemma split_nil : split ([] : List (L ⊕ R)) = ([], empty, []) := rfl
@[simp] lemma split_cons (a : L ⊕ R) (w : List (L ⊕ R)) :
    split (a :: w) = partsCons a (split w) := rfl

lemma pushBalanced_empty (p : Parts L R) : pushBalanced empty p = p := by
  rcases p with ⟨_ | ⟨⟨e, c⟩, cs⟩, m, os⟩ <;> rfl

lemma split_balanced_append (d : Dyck L R) (w : List (L ⊕ R)) :
    split (d.val ++ w) = pushBalanced d (split w) := by
  obtain ⟨v, hv⟩ := d
  induction hv generalizing w with
  | nil => exact (pushBalanced_empty (split w)).symm
  | @pair o c v e hv he ihv ihe =>
    simp only [List.cons_append, List.append_assoc]
    change ∀ w', split (v ++ w') = pushBalanced ⟨v, hv⟩ (split w') at ihv
    change ∀ w', split (e ++ w') = pushBalanced ⟨e, he⟩ (split w') at ihe
    rw [split_cons, ihv, split_cons, ihe]
    cases h : split w with
    | mk cs rest =>
      rcases rest with ⟨m, os⟩
      cases cs with
      | nil =>
        simp [partsCons, pushBalanced, empty, join, pair, List.append_assoc]
      | cons a cs =>
        obtain ⟨f, r⟩ := a
        simp [partsCons, pushBalanced, empty, join, pair, List.append_assoc]

def encodeClose (p : Dyck L R × L) : List (L ⊕ R) :=
  p.1.val ++ [.inl p.2]

def encodeOpen (p : R × Dyck L R) : List (L ⊕ R) :=
  .inr p.1 :: p.2.val

def assemble (p : Parts L R) : List (L ⊕ R) :=
  p.1.flatMap encodeClose ++ p.2.1.val ++ p.2.2.flatMap encodeOpen

lemma assemble_pushBalanced (d : Dyck L R) (p : Parts L R) :
    assemble (pushBalanced d p) = d.val ++ assemble p := by
  rcases p with ⟨_ | ⟨⟨e, c⟩, cs⟩, m, os⟩ <;>
    simp [pushBalanced, assemble, encodeClose, join, List.append_assoc]

lemma assemble_partsCons (a : L ⊕ R) (p : Parts L R) :
    assemble (partsCons a p) = a :: assemble p := by
  rcases p with ⟨_ | ⟨⟨d, c⟩, cs⟩, m, os⟩ <;> cases a <;>
    simp only [partsCons, assemble_pushBalanced] <;>
    simp [assemble, encodeClose, encodeOpen, empty, pair, List.append_assoc]

@[simp] lemma assemble_split (w : List (L ⊕ R)) : assemble (split w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [assemble_partsCons, ih]

private lemma split_assemble_open (os : List (R × Dyck L R)) :
    split (os.flatMap encodeOpen) = ([], empty, os) := by
  induction os with
  | nil => rfl
  | cons p os ih =>
    obtain ⟨o, d⟩ := p
    simp [encodeOpen, split_balanced_append, ih, pushBalanced, partsCons, join, empty]

@[simp] lemma split_assemble (p : Parts L R) : split (assemble p) = p := by
  rcases p with ⟨cs, m, os⟩
  induction cs with
  | nil =>
    simp [assemble, split_balanced_append, split_assemble_open, pushBalanced, join, empty]
  | cons d cs ih =>
    obtain ⟨d, c⟩ := d
    have ha : assemble ((d, c) :: cs, m, os) =
        d.val ++ .inl c :: assemble (cs, m, os) := by
      simp [assemble, encodeClose, List.append_assoc]
    rw [ha]
    rw [split_balanced_append, split_cons, ih]
    simp [partsCons, pushBalanced, join, empty]

def partsEquiv : List (L ⊕ R) ≃ Parts L R :=
  ⟨split, assemble, assemble_split, split_assemble⟩

/-- The outermost pair and the remainder of a nonempty balanced word. -/
noncomputable def dyckEquiv : Unit ⊕ (R × Dyck L R × L × Dyck L R) ≃ Dyck L R := by
  apply Equiv.ofBijective (Sum.elim (fun _ => empty) (fun p => pair p.1 p.2.1 p.2.2.1 p.2.2.2))
  constructor
  · rintro (_ | ⟨o, d, c, e⟩) (_ | ⟨o', d', c', e'⟩) h
    · rfl
    · have hn : ([] : List (L ⊕ R)) = .inr o' :: (d'.val ++ .inl c' :: e'.val) :=
        congrArg Subtype.val h
      cases hn
    · have hn : (.inr o :: (d.val ++ .inl c :: e.val) : List (L ⊕ R)) = [] :=
        congrArg Subtype.val h
      cases hn
    · have hv := List.cons.inj (congrArg Subtype.val h :
        .inr o :: (d.val ++ .inl c :: e.val) = .inr o' :: (d'.val ++ .inl c' :: e'.val))
      have ho : o = o' := Sum.inr.inj hv.1
      subst o'
      have heq : d.val ++ .inl c :: e.val = d'.val ++ .inl c' :: e'.val := hv.2
      have hs := congrArg split heq
      simp [split_balanced_append, pushBalanced, partsCons, empty, join] at hs
      aesop
  · rintro ⟨_, h⟩
    cases h with
    | nil => exact ⟨.inl (), rfl⟩
    | pair o c hd he => exact ⟨.inr (o, ⟨_, hd⟩, c, ⟨_, he⟩), rfl⟩

end Brackets
end CesaroCFL
