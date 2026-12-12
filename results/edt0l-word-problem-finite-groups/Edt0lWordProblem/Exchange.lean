import Edt0lWordProblem.Reveal

/-!
# From finite chunk records to polynomially many exchange records

The key comparison aligns the long chunks by their label and position.
Every short chunk has identical output in the two suffixes by hypothesis.
This handles empty chunks without choosing an order for coincident cuts.
-/

namespace Edt0lWordProblem

universe u v l q
variable {X : Type u} {G : Type v} [Group G] {ev : FreeMonoid X →* G}
    {L : Type l} {R : Type q} {D N : ℕ}

namespace Chunks

private theorem splice_eq {cs ds : List L} {y z : L → List X}
    (short : ∀ a ∈ cs, (y a).length ≤ 1 → y a = z a)
    (align : ∀ a i j, Located cs y a i j → Located ds z a i j)
    (out : List X)
    (left : ∀ p, Fixed cs y p → out[p]? = (cs.flatMap y)[p]?)
    (right : ∀ p, ¬ Fixed cs y p → out[p]? = (ds.flatMap z)[p]?) :
    out = cs.flatMap z := by
  have len : ∀ a ∈ cs, (z a).length = (y a).length := by
    intro a ha
    by_cases h : (y a).length ≤ 1
    · rw [short a ha h]
    · obtain ⟨P,Q,e⟩ := List.mem_iff_append.mp ha
      obtain ⟨_,_,_,_,_,eq⟩ := align a (P.flatMap y).length (y a).length
        ⟨Nat.lt_of_not_le h, P,Q,e,rfl,rfl⟩
      exact eq
  apply List.ext_getElem?
  intro p
  by_cases hp : p < (cs.flatMap y).length
  · obtain ⟨a⟩ := nonempty_at_of_lt_length_flatMap hp
    have e : (a.pre.flatMap z).length = (a.pre.flatMap y).length := by
      apply prefix_length
      intro b hb
      have sub : a.pre ++ a.a :: a.post = cs := a.eq.symm
      exact len b (sub ▸ List.mem_append_left (a.a :: a.post) hb)
    rw [a.read z e (len _ a.mem)]
    by_cases h : Fixed cs y p
    · rw [left p h, a.read y rfl rfl, short _ a.mem (h a)]
    · have long : 1 < (y a.a).length := by
        by_contra small
        apply h
        intro b
        rw [b.same a]
        omega
      obtain ⟨_,P,Q,eq,ei,ej⟩ := align _ _ _ (a.located long)
      let b : At ds z p := ⟨P,a.a,Q,eq,by rw [ei]; exact a.lo,
        by rw [ei,ej]; exact a.hi⟩
      rw [right p h,b.read z rfl rfl]
      dsimp only [b]
      rw [ei]
  · have fixed : Fixed cs y p := fun a => (hp a.lt).elim
    rw [left p fixed,List.getElem?_eq_none (Nat.le_of_not_lt hp),
      List.getElem?_eq_none (by rw [prefix_length len]; omega)]

variable {w : List X} (s : Chunks w L D)

private noncomputable def coordinates (e : w.length = N) (t : ℕ) (a : L) : Place N :=
  (Fin.cast (congrArg Nat.succ e) (s.place t a).1, Fin.cast (congrArg Nat.succ e) (s.place t a).2)

private theorem align {w' : List X} (s' : Chunks w' L D)
    {e : w.length = N} {e' : w'.length = N} {t u : ℕ}
    (same : s.coordinates e t = s'.coordinates e' u) (a : L) (i j : ℕ)
    (h : Located (s.chunks t) (s.yield t) a i j) :
    Located (s'.chunks u) (s'.yield u) a i j := by
  have c := congrFun same a
  have i' := congrArg (fun v => v.1.val) c
  have j' := congrArg (fun v => v.2.val) c
  simp only [coordinates, Fin.val_cast] at i' j'
  rw [s'.place_iff, ← i', ← j']
  exact (s.place_iff _ _ _ _).mp h

variable [Fintype L]
private noncomputable def adjusted (e : w.length = N) :
    Sweep N (Fintype.card L * D + 1) (Fintype.card L * 2) := e ▸ s.sweep

private theorem adjusted_zero (e : w.length = N) (p : ℕ) :
    ¬ (s.adjusted e).Seen 0 p := by cases e; exact id

private theorem adjusted_succ (e : w.length = N) (p t : ℕ) :
    (s.adjusted e).Seen (t+1) p ↔ s.IsVisible t p := by cases e; rfl

end Chunks

namespace ChunkExchange

open Chunks

variable (E : ChunkExchange ev L R D) [Fintype L] [Fintype R]

/-- One value for the artificial initial stage plus the original finite-state
record, and a pair of positions for each possible label. -/
private noncomputable def code (x : UnitWord ev N) (t : ℕ) : Option R × (L → Place N) :=
  match t with
  | 0 => (none, fun _ => (0,0))
  | i+1 => (some (E.record x.val x.property.2 i),
    (E.run x.val x.property.2).coordinates x.property.1 i)

include E in
theorem nonempty_exchange (N : ℕ) :
    Nonempty (Exchange ev N (Fintype.card L * D + 1) (Fintype.card L * 2)
      ((Fintype.card R + 1) * (N+1)^(2 * Fintype.card L))) := by
  classical
  let A := Option R × (L → Place N)
  have size : Fintype.card A = (Fintype.card R + 1) * (N+1)^(2 * Fintype.card L) := by
    simp only [A, Place, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
      Fintype.card_fin, pow_mul, pow_two]
  let number := Fintype.equivFinOfCardEq size
  refine ⟨⟨fun x => (E.run x.val x.property.2).adjusted x.property.1,
    fun x t => number (E.code x t), ?_⟩⟩
  rintro x y (_|t) (_|u) h out left right
  · have eq : out = y.val := List.ext_getElem? fun p =>
      right p ((E.run x.val x.property.2).adjusted_zero x.property.1 p)
    rw [eq]
    exact y.property.2
  · have := number.injective h
    simp [A, code] at this
  · have := number.injective h
    simp [A, code] at this
  · have eq := number.injective h
    simp only [A, code, Prod.mk.injEq, Option.some.injEq] at eq
    obtain ⟨unit,short⟩ := E.exchange _ _ _ _ t u eq.1
    let a := E.run x.val x.property.2
    let b := E.run y.val y.property.2
    have align := a.align b eq.2
    have z := Chunks.splice_eq short align out (by
        intro p hp
        rw [a.output]
        exact left p ((a.adjusted_succ x.property.1 p t).mpr hp))
      (by
        intro p hp
        rw [b.output]
        exact right p (fun e => hp ((a.adjusted_succ x.property.1 p t).mp e)))
    rw [z]
    exact unit

end ChunkExchange

/-- Finite chunk records for each alphabet suffice for polynomial exchange. -/
theorem hasPolynomialExchange_of_exists_chunkExchange
    (H : ∀ (X : Type v) [Finite X] (ev : FreeMonoid X →* G),
      ∃ (L : Type l) (R : Type q) (_ : Finite L) (_ : Finite R) (D : ℕ),
      Nonempty (ChunkExchange ev L R D)) :
    HasPolynomialExchange G := by
  intro X _ ev
  obtain ⟨L,R,hL,hR,D,⟨E⟩⟩ := H X ev
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  exact ⟨_,_,_,_, E.nonempty_exchange⟩

end Edt0lWordProblem
