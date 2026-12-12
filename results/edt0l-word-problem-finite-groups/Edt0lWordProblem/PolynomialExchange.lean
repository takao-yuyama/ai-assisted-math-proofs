import Edt0lWordProblem.Alphabet
import Edt0lWordProblem.Derivations
import Edt0lWordProblem.Exchange
import Edt0lWordProblem.Markers

/-! # Uniform exchange for every finite alphabet over an infinite group -/

namespace Edt0lWordProblem

universe u

/-- A single EDT0L word problem gives bounded refinements and finite
suffix records on any finite alphabet over the group. -/
theorem HasEDT0LWordProblem.exists_chunkExchange {G : Type u} [Group G] [Infinite G]
    (h : HasEDT0LWordProblem G) (Y : Type u) [Finite Y] (f : FreeMonoid Y →* G) :
    ∃ (L R : Type u) (_ : Finite L) (_ : Finite R) (D : ℕ),
      Nonempty (ChunkExchange f L R D) := by
  obtain ⟨X, hX, e, he, s, hs⟩ := h
  have := nontrivial_of_freeMonoid_surjective e he
  obtain ⟨D, hD⟩ := s.exists_bound
  obtain ⟨d⟩ := Decoder.nonempty_decoder s.Nonterminal e he f
  have : Finite s.Nonterminal := s.finiteNonterminal
  exact ⟨d.Label, d.Record, inferInstance, inferInstance, D,
    s.nonempty_chunkExchange d hs exists_marked hD⟩

/-- If the word problem on one finite generating alphabet is EDT0L, all
finite alphabets admit sweeps with polynomially many exchange records. -/
theorem HasEDT0LWordProblem.hasPolynomialExchange {G : Type u} [Group G] [Infinite G]
    (h : HasEDT0LWordProblem G) : HasPolynomialExchange G :=
  hasPolynomialExchange_of_exists_chunkExchange h.exists_chunkExchange


private def Chunks.mapLetters {X : Type u} {L : Type u} {w : List X} {D : ℕ}
    (c : Chunks w L D) (p : X → Bool) (v : List Bool) (hv : w.map p = v) : Chunks v L D where
  chunks := c.chunks
  yield t a := (c.yield t a).map p
  output t := by rw [← hv]; simpa [List.map_flatMap] using congrArg (List.map p) (c.output t)
  refine t := by
    obtain ⟨F, hF, h⟩ := c.refine t
    refine ⟨F, hF, fun a ha => ⟨(h a ha).1, ?_⟩⟩
    simpa [List.map_flatMap] using congrArg (List.map p) (h a ha).2
  initial := c.initial
  final := by simpa using c.final
  unique t := by simpa using c.unique t

/-- The Boolean alphabet can be used independently of the group's universe. -/
theorem HasEDT0LWordProblem.exists_chunkExchange_bool {G : Type u} [Group G] [Infinite G]
    (h : HasEDT0LWordProblem G) (f : FreeMonoid Bool →* G) :
    ∃ (L R : Type u) (_ : Finite L) (_ : Finite R) (D : ℕ),
      Nonempty (ChunkExchange f L R D) := by
  let up : Bool → ULift.{u} Bool := ULift.up
  let e := f.comp (FreeMonoid.map (ULift.down : ULift.{u} Bool → Bool))
  have eval (w : List (ULift.{u} Bool)) :
      e (FreeMonoid.ofList w) = f (FreeMonoid.ofList (w.map ULift.down)) := rfl
  have inv (w : List Bool) : (w.map up).map ULift.down = w := by simp [up, Function.comp_def]
  have hit (w : List Bool) (hw : f (FreeMonoid.ofList w) = 1) :
      e (FreeMonoid.ofList (w.map up)) = 1 := by rw [eval, inv, hw]
  obtain ⟨L, R, hL, hR, D, ⟨E⟩⟩ := h.exists_chunkExchange _ e
  refine ⟨L, R, hL, hR, D, ⟨fun w hw =>
    (E.run _ (hit w hw)).mapLetters ULift.down w (inv w),
    fun w hw => E.record _ (hit w hw), ?_⟩⟩
  intro x y hx hy t u hh
  obtain ⟨hunit, hshort⟩ := E.exchange _ _ _ _ t u hh
  constructor
  · rw [eval, List.map_flatMap] at hunit
    exact hunit
  · intro a ha hlen
    exact congrArg (List.map ULift.down) (hshort a ha (by
      simpa [Chunks.mapLetters] using hlen))

end Edt0lWordProblem
