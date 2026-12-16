import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Tauto

/-! Coherent assignments of directions at a family of vertices. A coordinate
is a star, with `none` its centre. The coherence rule prevents the intervals
in the product from branching away from both ends at different coordinates. -/
namespace WellNestedWordProblem.Pretree

open Set

variable {D : Type*}

noncomputable def starMedian (a b c : Option D) : Option D := by
  classical
  exact if a = b then a else if a = c then a else if b = c then b else none

def StarBetween (a b c : Option D) : Prop :=
  (a = c → b = a) ∧ (b = a ∨ b = c ∨ b = none)

theorem starMedian_some_iff {a b c : Option D} {d : D} :
    starMedian a b c = some d ↔
      (a = some d ∧ b = some d) ∨ (a = some d ∧ c = some d) ∨ (b = some d ∧ c = some d) := by
  classical
  unfold starMedian
  split_ifs <;> grind

theorem starBetween_symm {a b c : Option D} : StarBetween a b c ↔ StarBetween c b a := by
  grind [StarBetween]

theorem starBetween_left (a b : Option D) : StarBetween a a b := by
  simp [StarBetween]

theorem starBetween_right (a b : Option D) : StarBetween a b b := by
  simp [StarBetween, eq_comm]

theorem starBetween_same {a b : Option D} (h : StarBetween a b a) : b = a :=
  h.1 rfl

theorem starBetween_trans {a b c d : Option D}
    (h : StarBetween a b c) (k : StarBetween a c d) : StarBetween a b d := by
  grind [StarBetween]

theorem starBetween_subpath {a b c d : Option D}
    (h : StarBetween a b c) (k : StarBetween a c d) : StarBetween b c d := by
  grind [StarBetween]

theorem starBetween_linear {a b u v : Option D}
    (hu : StarBetween a u b) (hv : StarBetween a v b) :
    StarBetween a u v ∨ StarBetween a v u := by
  grind [StarBetween]

theorem starMedian_inter {a b c x : Option D} :
    StarBetween a x (starMedian a b c) ↔ StarBetween a x b ∧ StarBetween a x c := by
  classical
  unfold starMedian
  split_ifs <;> grind [StarBetween]

/-- If two points of a star lie in a prescribed order and the first does
not belong to the interval to the second, both comparisons are strict. -/
private theorem not_starBetween {a b u v : Option D}
    (hu : StarBetween a u b) (fail : ¬ StarBetween a u v) :
    a ≠ b ∧ u ≠ a ∧ v ≠ b := by
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    exact fail (by rw [hu.1 eq]; exact starBetween_left _ _)
  · intro eq
    exact fail (eq ▸ starBetween_left _ _)
  · intro eq
    exact fail (eq ▸ hu)

variable {P : Type*} {Direction : P → Type*}
variable (toward : ∀ ⦃p q : P⦄, p ≠ q → Direction p)

/-- Coherence is witnessed at either of each pair of distinct coordinates.
At that coordinate the assignment points toward the other coordinate. -/
def Coherent (f : (p : P) → Option (Direction p)) : Prop :=
  ∀ ⦃p q : P⦄ (h : p ≠ q), f p = some (toward h) ∨ f q = some (toward h.symm)

abbrev Point := {f // Coherent toward f}

namespace Point

def Between (a b c : Point toward) : Prop :=
  ∀ p, StarBetween (a.val p) (b.val p) (c.val p)

def interval (a b : Point toward) : Set (Point toward) := {v | Between toward a v b}

variable {toward}

theorem between_left (a b : Point toward) : Between toward a a b :=
  fun _ => starBetween_left _ _

theorem between_right (a b : Point toward) : Between toward a b b :=
  fun _ => starBetween_right _ _

theorem between_symm {a b c : Point toward} (h : Between toward a b c) : Between toward c b a :=
  fun p => starBetween_symm.mp (h p)

theorem between_same {a b : Point toward} (h : Between toward a b a) : b = a := by
  apply Subtype.ext
  exact funext fun p => starBetween_same (h p)

theorem between_trans {a b c d : Point toward}
    (h : Between toward a b c) (k : Between toward a c d) : Between toward a b d :=
  fun p => starBetween_trans (h p) (k p)

private theorem between_subpath {a b c d : Point toward}
    (h : Between toward a b c) (k : Between toward a c d) : Between toward b c d :=
  fun p => starBetween_subpath (h p) (k p)

theorem between_antisymm {a b c : Point toward}
    (h : Between toward a b c) (k : Between toward a c b) : b = c := by
  apply Subtype.ext
  apply funext
  intro p
  have hp := h p
  have kp := k p
  grind [StarBetween]

theorem between_linear {a b u v : Point toward}
    (hu : Between toward a u b) (hv : Between toward a v b) :
    Between toward a u v ∨ Between toward a v u := by
  classical
  by_contra bad
  have first : ¬ Between toward a u v := fun h => bad (Or.inl h)
  have second : ¬ Between toward a v u := fun h => bad (Or.inr h)
  obtain ⟨p, hp⟩ := not_forall.mp first
  obtain ⟨q, hq⟩ := not_forall.mp second
  have ne : p ≠ q := by
    rintro rfl
    exact (starBetween_linear (hu p) (hv p)).elim hp hq
  obtain ⟨ap, up, vp⟩ := not_starBetween (hu p) hp
  obtain ⟨aq, vq, uq⟩ := not_starBetween (hv q) hq
  rcases a.property ne with pa | qa
  · have qb := (b.property ne).resolve_left (fun h => ap (pa.trans h.symm))
    have qu := (u.property ne).resolve_left (fun h => up (h.trans pa.symm))
    exact uq (qu.trans qb.symm)
  · have pb := (b.property ne).resolve_right (fun h => aq (qa.trans h.symm))
    have pv := (v.property ne).resolve_right (fun h => vq (h.trans qa.symm))
    exact vp (pv.trans pb.symm)

noncomputable def median (a b c : Point toward) : Point toward :=
  ⟨fun p => starMedian (a.val p) (b.val p) (c.val p), by
    intro p q ne
    simp only [starMedian_some_iff]
    have ha := a.property ne
    have hb := b.property ne
    have hc := c.property ne
    tauto⟩

theorem interval_inter (a b c : Point toward) :
    interval toward a b ∩ interval toward a c = interval toward a (median a b c) := by
  ext w
  constructor
  · rintro ⟨left, right⟩ p
    exact starMedian_inter.mpr ⟨left p, right p⟩
  · intro hw
    exact ⟨fun p => (starMedian_inter.mp (hw p)).1, fun p => (starMedian_inter.mp (hw p)).2⟩

theorem interval_split {a b c : Point toward} (inside : Between toward a b c) :
    interval toward a c = interval toward a b ∪ interval toward b c := by
  ext v
  constructor
  · intro near
    rcases between_linear near inside with h | h
    · exact Or.inl h
    · exact Or.inr (between_subpath h near)
  · rintro (h | h)
    · exact between_trans h inside
    · exact between_symm (between_trans (between_symm h) (between_symm inside))

/-- A centre at coordinate `p` is forced to point towards `p` at every other
coordinate. In particular any specified family of centres is injective. -/
theorem center_other {p q : P} (z : Point toward) (centre : z.val p = none) (ne : p ≠ q) :
    z.val q = some (toward ne.symm) :=
  (z.property ne).resolve_left (by simp [centre])

theorem center_unique (u v : Point toward) (p : P)
    (hu : u.val p = none) (hv : v.val p = none) : u = v := by
  apply Subtype.ext
  apply funext
  intro q
  by_cases eq : q = p
  · subst q
    exact hu.trans hv.symm
  · exact (center_other u hu (Ne.symm eq)).trans (center_other v hv (Ne.symm eq)).symm

theorem centers_injective (centre : P → Point toward) (hit : ∀ p, (centre p).val p = none) :
    Function.Injective centre := by
  intro p q eq
  by_contra ne
  have other := center_other (centre p) (hit p) ne
  rw [eq, hit] at other
  simp at other

theorem center_between {a b : Point toward} {p : P} (z : Point toward)
    (centre : z.val p = none) (diff : a.val p ≠ b.val p) : Between toward a z b := by
  intro q
  by_cases same : p = q
  · subst q
    exact ⟨fun h => (diff h).elim, Or.inr (Or.inr centre)⟩
  have zq := center_other z centre same
  have matching : z.val q = a.val q ∨ z.val q = b.val q := by
    rcases a.property same with h | h
    · have hb := (b.property same).resolve_left (fun e => diff (h.trans e.symm))
      exact Or.inr (zq.trans hb.symm)
    · exact Or.inl (zq.trans h.symm)
  exact ⟨fun e => matching.elim id (fun h => h.trans e.symm), matching.imp id Or.inl⟩

/-- The interval is finite exactly when the endpoints disagree at only
finitely many coordinates, provided the centre of every coordinate occurs. -/
theorem finite_interval_iff (centre : P → Point toward) (hit : ∀ p, (centre p).val p = none)
    (a b : Point toward) :
    (interval toward a b).Finite ↔ {p : P | a.val p ≠ b.val p}.Finite := by
  classical
  constructor
  · intro fin
    apply Set.Finite.of_finite_image (f := centre) _ (centers_injective centre hit).injOn
    apply fin.subset
    rintro _ ⟨p, diff, rfl⟩
    exact center_between (centre p) (hit p) diff
  · intro fin
    let Diffs := {p : P | a.val p ≠ b.val p}
    let _ : Finite Diffs := fin.to_subtype
    let Options (p : Diffs) : Set (Option (Direction p.val)) := {a.val p.val, b.val p.val, none}
    let _ (p : Diffs) : Finite (Options p) :=
      (((finite_singleton (none : Option (Direction p.val))).insert (b.val p.val)).insert (a.val p.val)).to_subtype
    let _ : Fintype Diffs := Fintype.ofFinite _
    let _ (p : Diffs) : Fintype (Options p) := Fintype.ofFinite _
    let f (x : interval toward a b) (p : Diffs) : Options p :=
      ⟨x.val.val p.val, (x.property p.val).2⟩
    apply Set.finite_coe_iff.mp
    apply Finite.of_injective f
    intro u v eq
    apply Subtype.ext
    apply Subtype.ext
    apply funext
    intro p
    by_cases same : a.val p = b.val p
    · exact ((u.property p).1 same).trans ((v.property p).1 same).symm
    · exact congrArg Subtype.val (congrFun eq ⟨p, same⟩)

#print axioms between_linear
#print axioms interval_inter
#print axioms interval_split
#print axioms finite_interval_iff
end Point
end WellNestedWordProblem.Pretree
