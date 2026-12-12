import Edt0lWordProblem.Chunks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-!
# Positions in a partition into chunks

A position belongs to exactly one nonempty chunk. Long chunks are named
uniquely by their label. Short chunks can repeat and need no coordinates.
-/
namespace Edt0lWordProblem.Chunks

universe u l
variable {X : Type u} {L : Type l} {cs : List L} {y : L → List X} {p : ℕ}

/-- An occurrence whose output contains the position `p`. -/
structure At (cs : List L) (y : L → List X) (p : ℕ) where
  pre : List L
  a : L
  post : List L
  eq : cs = pre ++ a :: post
  lo : (pre.flatMap y).length ≤ p
  hi : p < (pre.flatMap y).length + (y a).length

theorem nonempty_at_of_lt_length_flatMap (hp : p < (cs.flatMap y).length) :
    Nonempty (At cs y p) := by
  induction cs generalizing p with
  | nil => simp at hp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append] at hp
    by_cases small : p < (y b).length
    · exact ⟨⟨[],b,bs,rfl, by simp, by simpa⟩⟩
    obtain ⟨q⟩ := ih (p := p - (y b).length) (by omega)
    refine ⟨⟨b::q.pre, q.a, q.post, congrArg (List.cons b) q.eq, ?_, ?_⟩⟩
    · simp only [List.flatMap_cons, List.length_append]
      have := q.lo
      omega
    · simp only [List.flatMap_cons, List.length_append]
      have := q.hi
      omega

theorem At.mem (q : At cs y p) : q.a ∈ cs := List.mem_iff_append.mpr ⟨_,_,q.eq⟩

theorem At.lt (q : At cs y p) : p < (cs.flatMap y).length := by
  rw [q.eq]
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
  have := q.hi
  omega

theorem At.read (q : At cs y p) (z : L → List X)
    (start : (q.pre.flatMap z).length = (q.pre.flatMap y).length)
    (len : (z q.a).length = (y q.a).length) :
    (cs.flatMap z)[p]? = (z q.a)[p - (q.pre.flatMap y).length]? := by
  have := q.lo
  have := q.hi
  conv => lhs; rw [q.eq]
  simp only [List.flatMap_append, List.flatMap_cons, List.getElem?_append, start, len]
  split_ifs <;> first | omega | rfl

theorem At.same (q r : At cs y p) : q.a = r.a := by
  have lo₁ := q.lo
  have lo₂ := r.lo
  have hi₁ := q.hi
  have hi₂ := r.hi
  rcases List.append_eq_append_iff.mp (q.eq.symm.trans r.eq) with
    ⟨_|⟨b,bs⟩, e, e'⟩ | ⟨_|⟨b,bs⟩, e, e'⟩
  · exact (List.cons.inj e').1
  · have eb : q.a = b := (List.cons.inj e').1
    rw [e] at lo₂
    simp only [List.flatMap_append, List.flatMap_cons, List.length_append, ← eb] at lo₂
    omega
  · exact (List.cons.inj e').1.symm
  · have eb : r.a = b := (List.cons.inj e').1
    rw [e] at lo₁
    simp only [List.flatMap_append, List.flatMap_cons, List.length_append, ← eb] at lo₁
    omega

def Fixed (cs : List L) (y : L → List X) (p : ℕ) : Prop :=
  ∀ q : At cs y p, (y q.a).length ≤ 1

/-- The output length of a prefix remains unchanged in a splice. -/
theorem prefix_length {z : L → List X}
    (e : ∀ a ∈ cs, (z a).length = (y a).length) :
    (cs.flatMap z).length = (cs.flatMap y).length := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.flatMap_cons, List.length_append, e a (by simp), ih (by
      intro b hb
      exact e b (by simp [hb]))]

/-- The possible endpoints of a long occurrence, with its start and length. -/
def Located (cs : List L) (y : L → List X) (a : L) (i j : ℕ) : Prop :=
  1 < (y a).length ∧ ∃ P Q, cs = P ++ a :: Q ∧ (P.flatMap y).length = i ∧ (y a).length = j

theorem Located.unique {a : L} {i j k m : ℕ}
    (h : (cs.filter fun b => 1 < (y b).length).Nodup)
    (s : Located cs y a i j) (t : Located cs y a k m) : i = k ∧ j = m := by
  obtain ⟨long,P,Q,e,rfl,rfl⟩ := s
  obtain ⟨_,R,S,e',rfl,rfl⟩ := t
  refine ⟨?_,rfl⟩
  rcases List.append_eq_append_iff.mp (e.symm.trans e') with
    ⟨_|⟨b,bs⟩, u, v⟩ | ⟨_|⟨b,bs⟩, u, v⟩
  · simp [u]
  · have eb : a = b := (List.cons.inj v).1
    rw [e', u, ← eb] at h
    simp [List.nodup_append, long] at h
  · simp [u]
  · have eb : a = b := (List.cons.inj v).1
    rw [e, u, ← eb] at h
    simp [List.nodup_append, long] at h

theorem At.located (q : At cs y p) (long : 1 < (y q.a).length) :
    Located cs y q.a (q.pre.flatMap y).length (y q.a).length :=
  ⟨long, q.pre, q.post, q.eq, rfl, rfl⟩

theorem Located.inside {a : L} {i j : ℕ}
    (s : Located cs y a i j) (lo : i ≤ p) (hi : p < i+j) : ¬ Fixed cs y p := by
  obtain ⟨long,P,Q,e,rfl,rfl⟩ := s
  intro fixed
  exact (Nat.not_le.mpr long) (fixed ⟨P,a,Q,e,lo,hi⟩)

theorem Located.bound {a : L} {i j : ℕ} (s : Located cs y a i j) :
    i+j ≤ (cs.flatMap y).length := by
  obtain ⟨_,P,Q,e,rfl,rfl⟩ := s
  rw [e]
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
  omega

variable {w : List X} {D : ℕ} (s : Chunks w L D)

abbrev Place (N : ℕ) := Fin (N+1) × Fin (N+1)

open Classical in
noncomputable def place (t : ℕ) (a : L) : Place w.length :=
  if h : ∃ v : Place w.length, Located (s.chunks t) (s.yield t) a v.1 v.2 then
    h.choose
  else (0,0)

theorem place_iff (t : ℕ) (a : L) (i j : ℕ) :
    Located (s.chunks t) (s.yield t) a i j ↔
    1 < j ∧ (s.place t a).1.val = i ∧ (s.place t a).2.val = j := by
  classical
  unfold place
  split
  next h =>
    have e := h.choose_spec
    constructor
    · intro l
      obtain ⟨e₁,e₂⟩ := e.unique (s.unique t) l
      obtain ⟨long,_,_,_,_,hl⟩ := l
      exact ⟨hl ▸ long, e₁, e₂⟩
    · rintro ⟨_,rfl,rfl⟩
      exact e
  next h =>
    constructor
    · intro l
      have b := l.bound
      rw [s.output] at b
      exact (h ⟨(⟨i,by omega⟩,⟨j,by omega⟩), l⟩).elim
    · simp
      omega

end Edt0lWordProblem.Chunks
