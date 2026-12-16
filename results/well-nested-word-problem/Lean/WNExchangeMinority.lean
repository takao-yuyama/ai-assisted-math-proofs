import Mathlib.Data.Fintype.Card

/-! The strict degree drop in the expanded mixed equation. -/
namespace WellNestedWordProblem.Exchange.Minority

inductive Tree (d : Nat) (I : Type) where
  | leaf (i : I)
  | node (children : Fin d → Tree d I)

variable {d : Nat} {I : Type}

def Uniform (color : I → Bool) (b : Bool) : Tree d I → Prop
  | .leaf i => color i = b
  | .node f => ∀ j, Uniform color b (f j)

inductive Within : Tree d I → Tree d I → Prop where
  | root (t) : Within t t
  | child {t : Tree d I} {f : Fin d → Tree d I} (j) : Within t (f j) → Within t (.node f)

theorem uniform_below (color : I → Bool) (b : Bool) {t u : Tree d I}
    (path : Within u t) (h : Uniform color b t) : Uniform color b u := by
  induction path with
  | root => exact h
  | child j _ ih => exact ih (h j)

private theorem minority (chosen : Fin d → Bool) (both : (∃ j, chosen j = true) ∧ (∃ j, chosen j = false)) :
    ∃ (b : Bool) (J : Finset (Fin d)), 0 < J.card ∧ 2*J.card ≤ d ∧
      ∀ j, (j ∈ J ↔ chosen j = b) := by
  classical
  let P := Finset.univ.filter (fun j => chosen j = true)
  let N := Pᶜ
  have hp (j) : j ∈ P ↔ chosen j = true := by simp [P]
  have hn (j) : j ∈ N ↔ chosen j = false := by simp [N,hp]
  have count : P.card + N.card = d := by
    simp [N]
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := both
  by_cases small : P.card ≤ N.card
  · exact ⟨true,P,Finset.card_pos.mpr ⟨x,(hp x).mpr hx⟩,by omega,hp⟩
  · exact ⟨false,N,Finset.card_pos.mpr ⟨y,(hn y).mpr hy⟩,by omega,hn⟩

/-- At a deepest nonmonochromatic subtree, each of its d children is
monochromatic, and a nonempty set of at most d/2 children carries one color.
The doubled equation involving just those children has degree strictly below d+1. -/
theorem strict_drop (t : Tree d I) (color : I → Bool)
    (mixed : ¬ Uniform color true t ∧ ¬ Uniform color false t) :
    ∃ (f : Fin d → Tree d I) (J : Finset (Fin d)) (b : Bool),
      Within (.node f) t ∧ 0 < J.card ∧ 2*J.card < d+1 ∧
      (∀ j ∈ J, Uniform color b (f j)) ∧ (∀ j ∉ J, Uniform color (!b) (f j)) := by
  classical
  induction t with
  | leaf i => cases e : color i <;> simp [Uniform,e] at mixed
  | node f ih =>
    by_cases deeper : ∃ j, ¬ Uniform color true (f j) ∧ ¬ Uniform color false (f j)
    · obtain ⟨j,hj⟩ := deeper
      obtain ⟨g,J,b,contains,nonempty,size,inside,out⟩ := ih j hj
      exact ⟨g,J,b,.child j contains,nonempty,size,inside,out⟩
    · let chosen (j : Fin d) := decide (Uniform color true (f j))
      have homo (j : Fin d) : Uniform color (chosen j) (f j) := by
        by_cases he : Uniform color true (f j)
        · simp [chosen,he]
        · have hn : Uniform color false (f j) := by
            by_contra neg; exact deeper ⟨j,he,neg⟩
          simpa [chosen,he] using hn
      have both (b : Bool) : ∃ j, chosen j = b := by
        by_contra! none
        have opposite (j : Fin d) : chosen j = !b := by
          specialize none j
          cases b <;> cases e : chosen j <;> simp_all
        have same : Uniform color (!b) (.node f) := fun j => opposite j ▸ homo j
        cases b <;> simp_all
      obtain ⟨b,J,pos,size,member⟩ := minority chosen ⟨both true,both false⟩
      refine ⟨f,J,b,.root _,pos,by omega,?_,?_⟩
      · intro j hj; exact (member j).mp hj ▸ homo j
      · intro j hj
        have neq (h : chosen j = b) := hj ((member j).mpr h)
        have e : chosen j = !b := by cases b <;> cases e : chosen j <;> simp_all
        exact e ▸ homo j

theorem of_opposite_rows (t : Tree d I) (color : I → Bool) (i j : I)
    (hi : Within (.leaf i) t) (hj : Within (.leaf j) t) (diff : color i ≠ color j) :
    ∃ (f : Fin d → Tree d I) (J : Finset (Fin d)) (b : Bool),
      Within (.node f) t ∧ 0 < J.card ∧ 2*J.card < d+1 ∧
      (∀ j ∈ J, Uniform color b (f j)) ∧ (∀ j ∉ J, Uniform color (!b) (f j)) := by
  apply strict_drop
  have notUniform (b : Bool) (h : Uniform color b t) : False :=
    diff ((uniform_below color b hi h).trans (uniform_below color b hj h).symm)
  exact ⟨notUniform true,notUniform false⟩

/-- In the separated column supplied by a grammar record, every selected
child contributes the same literal mask bit at every letter of every leaf
cell below it. The other children contribute the opposite bit. -/
theorem record_drop (t : Tree d I) (flags : I → List Bool)
    (visited : ∀ r, Within (.leaf r) t) (nonempty : ∀ r, (∃ z, z ∈ flags r))
    (pure : ∀ r, ∃ b, ∀ z ∈ flags r, z = b) (i j : I) (b : Bool)
    (first : ∀ z ∈ flags i, z=b) (second : ∀ z ∈ flags j, z= !b) :
    ∃ (f : Fin d → Tree d I) (J : Finset (Fin d)) (v : Bool),
      Within (.node f) t ∧ 0 < J.card ∧ 2*J.card < d+1 ∧
      (∀ a ∈ J, ∀ r, Within (.leaf r) (f a) → ∀ z ∈ flags r, z = v) ∧
      (∀ a ∉ J, ∀ r, Within (.leaf r) (f a) → ∀ z ∈ flags r, z = !v) := by
  classical
  choose color mono using pure
  obtain ⟨x,hx⟩ := nonempty i
  obtain ⟨y,hy⟩ := nonempty j
  have left := (mono i x hx).symm.trans (first x hx)
  have right := (mono j y hy).symm.trans (second y hy)
  have diff : color i ≠ color j := by rw [left,right]; cases b <;> decide
  obtain ⟨f,J,v,path,pos,drop,on,off⟩ := of_opposite_rows t color i j (visited _) (visited _) diff
  exact ⟨f,J,v,path,pos,drop,
    fun a h r p z hz => (mono r z hz).trans (uniform_below color v p (on a h)),
    fun a h r p z hz => (mono r z hz).trans (uniform_below color (!v) p (off a h))⟩

#print axioms record_drop
#print axioms of_opposite_rows
end WellNestedWordProblem.Exchange.Minority
