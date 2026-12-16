import WNPlaneInverse
import WNPlaneCyclic
import WNGeometryOrdinary
import WNGeometryRips
import Mathlib.GroupTheory.Presentation

/-! A four-point bound on the marked word metric gives a finite presentation.
The proof splits long closed words along a strictly shorter chord. -/

namespace WellNestedWordProblem.Classification

open WellNestedWordProblem.Geometry MullerSchupp.CenterGeometry WNPlane
open MullerSchupp.GrammarDifferences (read read_append)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] {ev : T → G}

private theorem read_concat {H : Type} [Group H] (val : T → H) (u v : List T) :
    read val (u ++ v) = read val u * read val v := read_append val u v

/-- Among the four quarter points of a long closed word, one of the
two indicated forward arcs admits a shorter chord. -/
private theorem quarter_chord (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (w : List T)
    (closed : read ev w = 1) (large : 4 * (C + 4) < w.length) :
    ∃ i, i + 2 * (w.length / 4) ≤ w.length ∧
      (wordDistance m).d (read ev (w.take i)) (read ev (w.take (i + 2 * (w.length / 4)))) <
        2 * (w.length / 4) := by
  let k := w.length / 4
  let D := wordDistance m
  let p (i : ℕ) := read ev (w.take i)
  have upper {i j : ℕ} (le : i ≤ j) : D.d (p i) (p j) ≤ j - i :=
    segment_upper m w le
  have wrap : p w.length = p 0 := by
    change read ev (w.take w.length) = (1 : G)
    simpa only [List.take_length] using closed
  by_cases first : D.d (p 0) (p (2 * k)) < 2*k
  · exact ⟨0, by omega, by simpa [p, D, k] using first⟩
  by_cases second : D.d (p k) (p (k + 2*k)) < 2*k
  · exact ⟨k, by dsimp [k]; omega, second⟩
  have three : k + 2*k = 3*k := by omega
  rw [three] at second
  have ab : D.d (p 0) (p k) ≤ k := by simpa using upper (i := 0) (j := k) (by omega)
  have cd : D.d (p (2*k)) (p (3*k)) ≤ k :=
    (upper (by omega)).trans (by omega)
  have cb : D.d (p k) (p (2*k)) ≤ k :=
    (upper (by omega)).trans (by omega)
  have ad : D.d (p 0) (p (3*k)) ≤ k+3 := by
    rw [← wrap, D.symm (p w.length) (p (3*k))]
    exact (upper (by dsimp [k]; omega)).trans (by dsimp [k]; omega)
  have four := hyp (p 0) (p (2*k)) (p k) (p (3*k))
  change D.d (p 0) (p (2*k)) + D.d (p k) (p (3*k)) ≤
    max (D.d (p 0) (p k) + D.d (p (2*k)) (p (3*k)))
      (D.d (p 0) (p (3*k)) + D.d (p k) (p (2*k))) + C at four
  have bound :
      max (D.d (p 0) (p k) + D.d (p (2*k)) (p (3*k)))
        (D.d (p 0) (p (3*k)) + D.d (p k) (p (2*k))) ≤ 2*k + 3 :=
    max_le (by omega) (by omega)
  dsimp [k] at *
  omega

private theorem split_long_word (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (w : List T)
    (closed : read ev w = 1) (large : 4 * (C + 4) < w.length) :
    ∃ u s v q : List T, w = u ++ s ++ v ∧ read ev q = read ev s ∧
      s.length + q.length < w.length ∧ u.length + q.length + v.length < w.length := by
  obtain ⟨i, inside, near⟩ := quarter_chord m C hyp w closed large
  let k := 2 * (w.length / 4)
  let u := w.take i
  let s := (w.drop i).take k
  let v := w.drop (i+k)
  have prefix_eq : w.take (i+k) = u ++ s := List.take_add ..
  have w_eq : w = u ++ s ++ v := by
    rw [← prefix_eq]
    exact (List.take_append_drop _ _).symm
  have dist_eq : (wordDistance m).d (read ev (w.take i)) (read ev (w.take (i+k))) =
      m.norm.len (read ev s) := by
    change MullerSchupp.CenterGeometry.dist m.norm (read ev u) (read ev (w.take (i+k))) = _
    rw [prefix_eq, read_concat]
    exact MullerSchupp.CenterGeometry.dist_offset _ _ _
  rw [dist_eq] at near
  obtain ⟨q, shorter, q_length⟩ := m.shortest (read ev s)
  have s_length : s.length = k := by
    simp only [s, List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  have whole : w.length = u.length+s.length+v.length := by
    conv_lhs => rw [w_eq]
    simp only [List.length_append]
  refine ⟨u,s,v,q,w_eq,shorter,?_,?_⟩
  · dsimp [k] at s_length
    omega
  · omega

private def positiveWord (w : List T) : FreeGroup T := (w.map FreeGroup.of).prod

private theorem positiveWord_eval {H : Type} [Group H] (f : FreeGroup T →* H) (w : List T) :
    f (positiveWord w) = read (fun t => f (FreeGroup.of t)) w := by
  induction w with
  | nil => exact map_one f
  | cons x xs ih =>
    change f (FreeGroup.of x * positiveWord xs) = f (FreeGroup.of x) * _
    rw [map_mul, ih]

private theorem read_inverse {H : Type} [Group H] (val : T → H) (inverse : T → T)
    (hn : ∀ t, val (inverse t) = (val t)⁻¹) (w : List T) :
    read val (w.reverse.map inverse) = (read val w)⁻¹ := by
  induction w with
  | nil => exact inv_one.symm
  | cons t tail ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, read_concat]
    change read val (tail.reverse.map inverse) * (val (inverse t) * 1) =
      (val t * read val tail)⁻¹
    rw [mul_one, ih, hn, mul_inv_rev]

/-- Finite presentability follows from the four-point condition alone. -/
theorem finite_presentation_of_four_point (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) : Group.IsFinitelyPresented G := by
  classical
  let _ : Finite T := finite_of_list m.letters m.all
  let B := 4 * (C + 4)
  let R : Set (FreeGroup T) :=
    {r | ∃ w : List T, w.length ≤ B ∧ read ev w = 1 ∧ positiveWord w = r}
  have finite : R.Finite := ((ballWords m.letters B).finite_toSet.image positiveWord).subset
    (by rintro r ⟨w, short, _, rfl⟩; exact ⟨w, ball_contains m.letters m.all B short, rfl⟩)
  let toG := FreeGroup.lift ev
  let toP := PresentedGroup.mk R
  let val (t : T) := toP (FreeGroup.of t)
  have eval (w : List T) : toG (positiveWord w) = read ev w := by
    simpa [toG] using positiveWord_eval toG w
  have small (w : List T) (short : w.length ≤ B) (closed : read ev w = 1) :
      read val w = 1 :=
    (positiveWord_eval toP w).symm.trans (PresentedGroup.one_of_mem ⟨w, short, closed, rfl⟩)
  choose inverse invG using m.symmetric
  have invP (t : T) : val (inverse t) = (val t)⁻¹ := by
    have closed : read ev [t,inverse t] = 1 := by
      change ev t * (ev (inverse t) * 1) = 1
      rw [mul_one, invG]
      exact mul_inv_cancel _
    have h := small [t,inverse t] (by dsimp [B]; omega) closed
    change val t * (val (inverse t) * 1) = 1 at h
    rw [mul_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have null_length (n : ℕ) : ∀ w : List T, w.length = n → read ev w = 1 → read val w = 1 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w size closed
      by_cases short : n ≤ B
      · exact small w (by omega) closed
      have large : 4 * (C + 4) < w.length := by simpa [B, size] using Nat.lt_of_not_ge short
      obtain ⟨u,s,v,q,eq,chord,first,second⟩ := split_long_word m C hyp w closed large
      have loop : read ev (s ++ q.reverse.map inverse) = 1 := by
        rw [read_concat, read_inverse ev inverse invG, chord]
        exact mul_inv_cancel _
      have image := ih (s ++ q.reverse.map inverse).length
        (by simpa only [List.length_append, List.length_map, List.length_reverse, ← size] using first)
        (s ++ q.reverse.map inverse) rfl loop
      rw [read_concat, read_inverse val inverse invP] at image
      have replacement : read val s = read val q := mul_inv_eq_one.mp image
      have closed' : read ev (u ++ q ++ v) = 1 := by
        simpa only [eq, read_concat, chord] using closed
      have image' := ih (u ++ q ++ v).length
        (by simpa only [List.length_append, ← size] using second) (u ++ q ++ v) rfl closed'
      simpa only [eq, read_concat, replacement] using image'
  have agree (u v : List T) (h : read ev u = read ev v) : read val u = read val v := by
    let w := u ++ v.reverse.map inverse
    have closed : read ev w = 1 := by
      change read ev (u ++ v.reverse.map inverse) = 1
      rw [read_concat, read_inverse ev inverse invG, h]
      exact mul_inv_cancel _
    have image := null_length w.length w rfl closed
    change read val (u ++ v.reverse.map inverse) = 1 at image
    rw [read_concat, read_inverse val inverse invP] at image
    exact mul_inv_eq_one.mp image
  let readP (g : G) := read val (m.generates g).choose
  have eval_read (u : List T) : readP (read ev u) = read val u :=
    agree _ _ (m.generates (read ev u)).choose_spec
  let f : G →* PresentedGroup R :=
    { toFun := readP
      map_one' := eval_read []
      map_mul' := by
        intro x y
        obtain ⟨u, rfl⟩ := m.generates x
        obtain ⟨v, rfl⟩ := m.generates y
        rw [← read_concat, eval_read, eval_read, eval_read, read_concat] }
  have factors : f.comp toG = toP := by
    apply FreeGroup.ext_hom
    intro t
    change readP (toG (FreeGroup.of t)) = val t
    rw [show toG (FreeGroup.of t) = ev t from FreeGroup.lift_apply_of ..]
    simpa [MullerSchupp.GrammarDifferences.read] using eval_read [t]
  have onto : Function.Surjective toG := by
    intro g
    obtain ⟨w, hw⟩ := m.generates g
    exact ⟨positiveWord w, (eval w).trans hw⟩
  have ker : toG.ker = Subgroup.normalClosure R := by
    apply le_antisymm
    · intro x h
      apply PresentedGroup.mk_eq_one_iff.mp
      change toP x = 1
      rw [← DFunLike.congr_fun factors x]
      change f (toG x) = 1
      rw [MonoidHom.mem_ker.mp h, map_one]
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨w, _, close, rfl⟩
      exact MonoidHom.mem_ker.mpr ((eval w).trans close)
  exact (Group.Presentation.ofFreeGroupHom toG onto R ker).isFinitelyPresented finite

end WellNestedWordProblem.Classification
