import Edt0lWordProblem.Spans

/-!
# Exposing short chunks one refinement at a time

The zero stage of a sweep is artificial. At stage t+1 the exposed letters
are those of chunks with output of length at most one at table time t.
-/

namespace Edt0lWordProblem.Chunks

universe u l
variable {X : Type u} {L : Type l} {cs : List L} {y z : L → List X}
  {p : ℕ} {w : List X} {D : ℕ} (s : Chunks w L D)

theorem At.child {f : L → List L} (q : At cs y p)
    (h : ∀ a ∈ cs, (f a).flatMap z = y a) :
    ∃ r : At (f q.a) z (p - (q.pre.flatMap y).length),
      ∃ a : At (cs.flatMap f) z p, a.a = r.a := by
  have lo := q.lo
  have hi := q.hi
  obtain ⟨r⟩ := nonempty_at_of_lt_length_flatMap (cs := f q.a) (y := z)
    (p := p - (q.pre.flatMap y).length) (by rw [h _ q.mem]; omega)
  have e : (q.pre.flatMap f).flatMap z = q.pre.flatMap y := by
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro b hb
    exact h b (List.mem_iff_append.mp hb |>.elim fun p hp => hp.elim fun r hr =>
      List.mem_iff_append.mpr ⟨p, r ++ q.a :: q.post, q.eq.trans (by simp [hr])⟩)
  refine ⟨r,⟨q.pre.flatMap f ++ r.pre, r.a, r.post ++ q.post.flatMap f, ?_, ?_, ?_⟩,rfl⟩
  · conv => lhs; rw [q.eq, List.flatMap_append, List.flatMap_cons, r.eq]
    simp
  · simp only [List.flatMap_append, e, List.length_append]
    have := r.lo
    omega
  · simp only [List.flatMap_append, e, List.length_append]
    have := r.hi
    omega

def IsVisible (t : ℕ) (p : ℕ) : Prop := Fixed (s.chunks t) (s.yield t) p

theorem isVisible_succ (t p : ℕ) (h : s.IsVisible t p) : s.IsVisible (t+1) p := by
  obtain ⟨f,eq,hf⟩ := s.refine t
  unfold IsVisible
  rw [eq]
  intro a
  obtain ⟨q⟩ := nonempty_at_of_lt_length_flatMap (cs := s.chunks t) (y := s.yield t) (p := p) (by
    rw [s.output, ← s.output (t+1), eq]
    exact a.lt)
  obtain ⟨r,b,hb⟩ := q.child (z := s.yield (t+1)) (f := f) (fun c hc => (hf c hc).2)
  have len := (hf q.a q.mem).2
  have hl := h q
  have le : (s.yield (t+1) r.a).length ≤ (s.yield t q.a).length := by
    rw [← len]
    conv => rhs; rw [r.eq]
    simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
    omega
  rw [a.same b, hb]
  exact le.trans hl

theorem isVisible_mono {i j p : ℕ} (le : i ≤ j) (h : s.IsVisible i p) :
    s.IsVisible j p := by
  induction le with
  | refl => exact h
  | step _ ih => exact s.isVisible_succ _ _ ih

theorem length_le_one_of_isVisible_zero (p : ℕ) (hp : p < w.length) (h : s.IsVisible 0 p) :
    w.length ≤ 1 := by
  obtain ⟨q⟩ := nonempty_at_of_lt_length_flatMap (cs := s.chunks 0) (y := s.yield 0) (p := p)
    (by rw [s.output]; exact hp)
  have len := s.initial
  rw [q.eq, List.length_append, List.length_cons] at len
  have e : q.pre = [] := List.length_eq_zero_iff.mp (by omega)
  have e' : q.post = [] := List.length_eq_zero_iff.mp (by omega)
  rw [← s.output 0, q.eq, e, e']
  simpa using h q

variable [Fintype L]

/-- All newly visible letters lie in a union of at most |L| × D singletons. -/
theorem exists_finset_cover_isVisible_succ (t : ℕ) :
    ∃ A : Finset ℕ, A.card ≤ Fintype.card L * D ∧
      ∀ p, ¬ s.IsVisible t p → s.IsVisible (t+1) p → p ∈ A := by
  classical
  obtain ⟨f,eq,hf⟩ := s.refine t
  let pos := fun x : L × Fin D =>
    (s.place t x.1).1.val + (((f x.1).take x.2.val).flatMap (s.yield (t+1))).length
  refine ⟨Finset.univ.image pos, Finset.card_image_le.trans (by simp), ?_⟩
  intro p old new
  unfold IsVisible Fixed at old
  push Not at old
  obtain ⟨q,long⟩ := old
  have start := ((s.place_iff t _ _ _).mp (q.located long)).2.1
  obtain ⟨r,a,ea⟩ := q.child (z := s.yield (t+1)) (f := f) (fun c hc => (hf c hc).2)
  unfold IsVisible at new
  rw [eq] at new
  have short := new a
  rw [ea] at short
  have len := (hf _ q.mem).1
  rw [r.eq, List.length_append, List.length_cons] at len
  refine Finset.mem_image.mpr ⟨(q.a, ⟨r.pre.length, by omega⟩), Finset.mem_univ _, ?_⟩
  dsimp only [pos]
  have take : (f q.a).take r.pre.length = r.pre := by
    conv => lhs; arg 2; rw [r.eq]
    simp
  rw [start,take]
  have := q.lo
  have := r.lo
  have := r.hi
  omega

private noncomputable def cuts (t : ℕ) : Finset ℕ :=
  Finset.univ.image (fun v : L × Bool =>
    let a := s.place t v.1
    if v.2 then a.1.val + a.2.val else a.1.val)

theorem cuts_le (t : ℕ) : (s.cuts t).card ≤ Fintype.card L * 2 :=
  Finset.card_image_le.trans (by simp)

private theorem carry {t a b p q : ℕ} (free : ∀ z ∈ s.cuts t, z ≤ a ∨ b ≤ z)
    (hp : a ≤ p) (hp' : p < b) (hq : a ≤ q) (hq' : q < b) :
    s.IsVisible t p → s.IsVisible t q := by
  intro yes j
  by_contra bad
  have loc := j.located (Nat.lt_of_not_le bad)
  obtain ⟨_,e₁,e₂⟩ := (s.place_iff _ _ _ _).mp loc
  have lo := free _ (Finset.mem_image.mpr ⟨(j.a,false),Finset.mem_univ _,rfl⟩)
  have hi := free _ (Finset.mem_image.mpr ⟨(j.a,true),Finset.mem_univ _,rfl⟩)
  simp only [Bool.false_eq_true, ite_false, ite_true, e₁, e₂] at lo hi
  have := j.lo
  have := j.hi
  exact loc.inside (p := p) (by omega) (by omega) yes

/-- The sweep uses two endpoints per long label, and an extra first step
to handle words of length at most one. -/
noncomputable def sweep : Sweep w.length (Fintype.card L * D + 1) (Fintype.card L * 2) where
  Seen t p := match t with
    | 0 => False
    | i+1 => s.IsVisible i p
  empty := by simp
  full := by
    obtain ⟨t,h⟩ := s.final
    exact ⟨t+1, fun _ _ q => h _ q.mem⟩
  mono := by
    rintro (_|i) (_|j) p le h
    · exact False.elim h
    · exact False.elim h
    · omega
    · exact s.isVisible_mono (by omega) h
  step := by
    rintro (_|t) a ha all
    · have := s.length_le_one_of_isVisible_zero a (by omega) (all a le_rfl (by omega)).2
      omega
    · obtain ⟨A,b,h⟩ := s.exists_finset_cover_isVisible_succ t
      have sub : Finset.Icc a (a + (Fintype.card L * D + 1)) ⊆ A := by
        intro p hp
        obtain ⟨e₁,e₂⟩ := Finset.mem_Icc.mp hp
        exact h p (all p e₁ e₂).1 (all p e₁ e₂).2
      have := Finset.card_le_card sub
      rw [Nat.card_Icc] at this
      omega
  cuts t := s.cuts (t-1)
  bound _ := s.cuts_le _
  flat := by
    rintro (_|t) a b _ free p q hp hp' hq hq'
    · exact Iff.rfl
    · exact ⟨s.carry free hp hp' hq hq', s.carry free hq hq' hp hp'⟩

end Edt0lWordProblem.Chunks
