import Edt0lWordProblem.Growth

/-!
# Bounded refinements of a word
-/

namespace Edt0lWordProblem

universe u v l q

/-- One derivation viewed through the letters it ultimately outputs. -/
structure Chunks {X : Type u} (w : List X) (L : Type l) (D : ℕ) where
  chunks : ℕ → List L
  yield : ℕ → L → List X
  output : ∀ t, (chunks t).flatMap (yield t) = w
  refine : ∀ t, ∃ f : L → List L, chunks (t+1) = (chunks t).flatMap f ∧
    ∀ a ∈ chunks t, (f a).length ≤ D ∧ (f a).flatMap (yield (t+1)) = yield t a
  initial : (chunks 0).length ≤ 1
  final : ∃ t, ∀ a ∈ chunks t, (yield t a).length ≤ 1
  unique : ∀ t, ((chunks t).filter fun a => 1 < (yield t a).length).Nodup

/-- The finite information needed to exchange two suffixes of table sequences. -/
structure ChunkExchange {X : Type u} {G : Type v} [Group G]
    (ev : FreeMonoid X →* G) (L : Type l) (R : Type q) (D : ℕ) where
  run : ∀ w : List X, ev (FreeMonoid.ofList w) = 1 → Chunks w L D
  record : ∀ w : List X, ev (FreeMonoid.ofList w) = 1 → ℕ → R
  exchange : ∀ x y hx hy t u, record x hx t = record y hy u →
    ev (FreeMonoid.ofList (((run x hx).chunks t).flatMap ((run y hy).yield u))) = 1 ∧
    ∀ a ∈ (run x hx).chunks t, ((run x hx).yield t a).length ≤ 1 →
      (run x hx).yield t a = (run y hy).yield u a

end Edt0lWordProblem
