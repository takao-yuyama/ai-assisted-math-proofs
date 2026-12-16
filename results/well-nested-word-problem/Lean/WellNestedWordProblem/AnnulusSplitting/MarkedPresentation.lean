import WellNestedWordProblem.AnnulusSplitting.PresentationComplex
import WNGeometryOrdinaryPresentation

/-! The finite simplicial model formed from a bouquet of subdivided generator
loops and one triangulated disk for each nonempty signed relator. -/

namespace WellNestedWordProblem.AnnulusSplitting.Presentation

open SimpleGraph WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.Electric.Combing (ordinaryWord)

namespace Generators

variable (T : Type)

/-- The common base vertex and two private vertices for each letter. -/
abbrev Vertex := Unit ⊕ (T ⊕ T)

abbrev root : Vertex T := .inl ()

abbrev first (t : T) : Vertex T := .inr (.inl t)

abbrev second (t : T) : Vertex T := .inr (.inr t)

variable {T} [DecidableEq T]

private inductive Cell : Finset (Vertex T) → Prop
  | point (x : Vertex T) : Cell {x}
  | start (t : T) : Cell {root T, first T t}
  | middle (t : T) : Cell {first T t, second T t}
  | finish (t : T) : Cell {second T t, root T}

/-- Three edges for each letter. The triangle that they bound is not a face. -/
def complex (T : Type) [DecidableEq T] : AbstractSimplicialComplex (Vertex T) where
  faces := {s | s.Nonempty ∧ ∃ u, Cell u ∧ s ⊆ u}
  isRelLowerSet_faces := by
    rintro s ⟨nonempty, u, cell, sub⟩
    exact ⟨nonempty, fun _ htu ht => ⟨ht, u, cell, htu.trans sub⟩⟩
  singleton_mem v := ⟨by simp, _, .point v, fun _ h => h⟩

theorem face_card_le_two {s : Finset (Vertex T)} (face : s ∈ (complex T).faces) :
    s.card ≤ 2 := by
  obtain ⟨_, u, cell, sub⟩ := face
  apply (Finset.card_le_card sub).trans
  cases cell <;> simp

theorem startAdj (t : T) : (baseGraph (complex T)).Adj (root T) (first T t) :=
  ⟨by simp, by exact ⟨by simp, _, .start t, fun _ h => h⟩⟩

theorem middleAdj (t : T) : (baseGraph (complex T)).Adj (first T t) (second T t) :=
  ⟨by simp, by exact ⟨by simp, _, .middle t, fun _ h => h⟩⟩

theorem finishAdj (t : T) : (baseGraph (complex T)).Adj (second T t) (root T) :=
  ⟨by simp, by exact ⟨by simp, _, .finish t, fun _ h => h⟩⟩

theorem preconnected : (baseGraph (complex T)).Preconnected := by
  have connects (x : Vertex T) : (baseGraph (complex T)).Reachable (root T) x := by
    rcases x with ⟨⟩ | (t | t)
    · exact ⟨.nil⟩
    · exact (startAdj t).reachable
    · exact (finishAdj t).symm.reachable
  intro x y
  exact (connects x).symm.trans (connects y)

def letter (t : T) : Bool → (baseGraph (complex T)).Walk (root T) (root T)
  | true => .cons (startAdj t) (.cons (middleAdj t) (.cons (finishAdj t) .nil))
  | false => .cons (finishAdj t).symm (.cons (middleAdj t).symm (.cons (startAdj t).symm .nil))

def word : List (T × Bool) → (baseGraph (complex T)).Walk (root T) (root T)
  | [] => .nil
  | (t, b) :: w => (letter t b).append (word w)

theorem word_length (w : List (T × Bool)) : (word w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨t,b⟩ := s
    cases b <;> simp [word, letter, ih, Nat.mul_succ]

variable {H : Type} [Group H]

private def label (ev : T → H) : Vertex T → Vertex T → H
  | .inr (.inr t), .inl _ => ev t
  | .inl _, .inr (.inr t) => (ev t)⁻¹
  | _, _ => 1

def voltage (ev : T → H) : Voltage (complex T) H where
  value := label ev
  self := by rintro (⟨⟩ | (t | t)) <;> rfl
  triangle := by
    intro x y z face
    obtain ⟨_, u, cell, sub⟩ := face
    have hx := sub (show x ∈ ({x,y,z} : Finset _) by simp)
    have hy := sub (show y ∈ ({x,y,z} : Finset _) by simp)
    have hz := sub (show z ∈ ({x,y,z} : Finset _) by simp)
    cases cell with
    | point t =>
      simp only [Finset.mem_singleton] at hx hy hz
      subst x y z
      rcases t with ⟨⟩ | (t | t) <;> simp [label]
    | start t | middle t | finish t =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        simp [label]

theorem voltage_value_map {G : Type} [Group G] (f : G →* H) (ev : T → G) (x y : Vertex T) :
    (voltage (fun t => f (ev t))).value x y = f ((voltage ev).value x y) := by
  rcases x with ⟨⟩ | (t | t) <;> rcases y with ⟨⟩ | (s | s) <;> simp [voltage, label]

private theorem old_edges_agree {R : Type} [DecidableEq R]
    (A : R → AttachingWalk (complex T)) (W : Voltage (Presentation.complex A) H)
    (v : Voltage (complex T) H) {a b x y : Vertex T} (edge : (baseGraph (complex T)).Adj a b)
    (agrees : W.value (old A a) (old A b) = v.value a b)
    (distinct : x ≠ y) (hx : x ∈ ({a,b} : Finset (Vertex T))) (hy : y ∈ ({a,b} : Finset (Vertex T))) :
    W.value (old A x) (old A y) = v.value x y := by
  have reverse : W.value (old A b) (old A a) = v.value b a := by
    have face : {old A a, old A b} ∈ (Presentation.complex A).faces :=
      ((oldGraphHom A).map_rel' edge).2
    rw [W.reverse face, v.reverse edge.2, agrees]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | assumption | exact (distinct rfl).elim

theorem voltage_agrees_of_generator_edges {R : Type} [DecidableEq R]
    (A : R → AttachingWalk (complex T)) (W : Voltage (Presentation.complex A) H) (ev : T → H)
    (start : ∀ t, W.value (old A (root T)) (old A (first T t)) = 1)
    (middle : ∀ t, W.value (old A (first T t)) (old A (second T t)) = 1)
    (finish : ∀ t, W.value (old A (second T t)) (old A (root T)) = ev t)
    {x y : Vertex T} (edge : (baseGraph (complex T)).Adj x y) :
    W.value (old A x) (old A y) = (voltage ev).value x y := by
  obtain ⟨_, s, cell, sub⟩ := edge.2
  have hx := sub (show x ∈ ({x,y} : Finset _) by simp)
  have hy := sub (show y ∈ ({x,y} : Finset _) by simp)
  cases cell with
  | point v =>
    simp only [Finset.mem_singleton] at hx hy
    exact (edge.ne (hx.trans hy.symm)).elim
  | start t => exact old_edges_agree A W (voltage ev) (startAdj t) (start t) edge.ne hx hy
  | middle t => exact old_edges_agree A W (voltage ev) (middleAdj t) (middle t) edge.ne hx hy
  | finish t => exact old_edges_agree A W (voltage ev) (finishAdj t) (finish t) edge.ne hx hy

theorem letter_value (ev : T → H) (t : T) (b : Bool) :
    walkValue (voltage ev) (letter t b) = if b then ev t else (ev t)⁻¹ := by
  cases b <;> simp [letter, voltage, label]

theorem word_value (ev : T → H) (w : List (T × Bool)) :
    walkValue (voltage ev) (word w) = FreeGroup.lift ev (ordinaryWord w) := by
  induction w with
  | nil => simp [word, ordinaryWord]
  | cons s w ih =>
    obtain ⟨t,b⟩ := s
    cases b <;> simp [word, walkValue_append, letter_value, ih, ordinaryWord]

end Generators

variable {T : Type} [DecidableEq T]

/-- Empty words do not affect the normal closure and get no disks. -/
abbrev RelatorIndex (words : List (List (T × Bool))) :=
  {i : Fin words.length // words[i] ≠ []}

def attachingWalks (words : List (List (T × Bool))) (r : RelatorIndex words) :
    AttachingWalk (Generators.complex T) where
  start := Generators.root T
  path := Generators.word words[r.val]
  three_le := by
    rw [Generators.word_length]
    have := List.length_pos_iff_ne_nil.mpr r.property
    omega

abbrev MarkedVertex (words : List (List (T × Bool))) := Vertex (attachingWalks words)

abbrev markedComplex (words : List (List (T × Bool))) := complex (attachingWalks words)

abbrev markedRoot (words : List (List (T × Bool))) : MarkedVertex words :=
  old (attachingWalks words) (Generators.root T)

theorem markedComplex_face_card (words : List (List (T × Bool)))
    {s : Finset (MarkedVertex words)} (face : s ∈ (markedComplex words).faces) :
    s.card ≤ 3 :=
  face_card_le_three _ (fun _ hs => (Generators.face_card_le_two hs).trans (by decide)) face

theorem markedComplex_preconnected (words : List (List (T × Bool))) :
    (baseGraph (markedComplex words)).Preconnected :=
  preconnected _ Generators.preconnected

variable {H : Type} [Group H]

/-- The voltage for the original evaluation map of the presentation. -/
def markedVoltage (ev : T → H) (words : List (List (T × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift ev (ordinaryWord w) = 1) :
    Voltage (markedComplex words) H :=
  extendVoltage _ (Generators.voltage ev) fun r =>
    (Generators.word_value ev words[r.val]).trans (valid _ (List.getElem_mem r.val.isLt))

def markedLoop (words : List (List (T × Bool))) (t : T) :
    (baseGraph (markedComplex words)).Walk (markedRoot words) (markedRoot words) :=
  (Generators.letter t true).map (oldGraphHom (attachingWalks words))

theorem markedLoop_value (ev : T → H) (words : List (List (T × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift ev (ordinaryWord w) = 1) (t : T) :
    walkValue (markedVoltage ev words valid) (markedLoop words t) = ev t := by
  exact (walkValue_old (attachingWalks words) (markedVoltage ev words valid) (Generators.voltage ev)
    (fun _ => rfl) (Generators.letter t true)).trans (Generators.letter_value ev t true)

end WellNestedWordProblem.AnnulusSplitting.Presentation
