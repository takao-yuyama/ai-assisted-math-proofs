import Edt0lWordProblem.Annotation
import Edt0lWordProblem.Levels
import Edt0lWordProblem.Chunks

/-!
# Exchanging suffixes of EDT0L derivations

A decoration of a word is chosen so that any factor containing at least
two retained letters cannot be repeated disjointly. At every boundary the
corresponding long chunks have distinct labels. Two suffixes with the same
finite decoder summary are interchangeable after any successful prefix.
-/

namespace Edt0lWordProblem.System
open FreeMonoid

universe u

variable {X Y G : Type u} [Group G] {e : FreeMonoid X →* G} {f : FreeMonoid Y →* G}
  (s : System X) (d : Decoder s.Nonterminal e f)

private structure Successful (w : List Y) (ts : List s.Table) : Prop where
  closed : (d.run d.start (s.derive ts).toList).1 = d.start
  output : erase (d.run d.start (s.derive ts).toList).2 = w
  unique : ∀ t, ((d.labels (s.future ts t) d.start (s.level ts t)).filter fun a =>
    1 < (d.out (s.future ts t) a).length).Nodup

private theorem exists_successful (hs : s.language = wordProblem e)
    (w : List Y) (hw : f (ofList w) = 1)
    (mark : ∃ m : List (Option Y), erase m = w ∧
      ∀ (L : Type u) (ls : List L) (F : L → List (Option Y)), ls.flatMap F = m →
        (ls.filter fun a => 1 < (erase (F a)).length).Nodup) :
    ∃ ts, s.Successful d w ts := by
  obtain ⟨m, hm, hmark⟩ := mark
  obtain ⟨v, hv⟩ := d.complete m
  obtain ⟨v', hv', hval⟩ := d.sound (v.map Sum.inl) (congrArg Prod.fst hv)
  obtain rfl := List.map_injective_iff.mpr Sum.inl_injective hv'
  have hword : v ∈ s.language := by
    rw [hs, mem_wordProblem, hval, hv]
    exact (congrArg (fun y => f (ofList y)) hm).trans hw
  obtain ⟨ts, ht⟩ := hword
  have hrun : d.run d.start (s.derive ts).toList = (d.start, m) := by
    rw [ht, toList_map, toList_ofList, hv]
  refine ⟨ts, congrArg Prod.fst hrun, by rw [hrun]; exact hm, ?_⟩
  intro t
  apply hmark d.Label _ (d.marked (s.future ts t))
  rw [d.labels_marked, s.finish, hrun]

private def chunks {w : List Y} {ts : List s.Table} {D : ℕ} (hD : s.Bounded D)
    (h : s.Successful d w ts) : Chunks w d.Label D where
  chunks t := d.labels (s.future ts t) d.start (s.level ts t)
  yield t := d.out (s.future ts t)
  output t := by rw [d.labels_out, s.finish, h.output]
  refine t := by
    obtain ⟨F, he, hF⟩ := s.exists_level_succ_eq_flatMap hD ts t
    refine ⟨fun a => d.labels (s.future ts (t+1)) a.2 (F a.1), ?_, ?_⟩
    · rw [he, d.labels_refine (fun a => (hF a).2)]
    · intro a _
      rw [d.labels_length, d.labels_out, (hF _).2]
      exact ⟨(hF _).1, rfl⟩
  initial := by rw [d.labels_length]; exact Nat.le_refl 1
  final := by
    refine ⟨ts.length, fun a _ => ?_⟩
    unfold Decoder.out Decoder.marked
    rw [s.future_last]
    exact d.small _ _
  unique := h.unique

private theorem exchange_unit (hs : s.language = wordProblem e)
    {x : List Y} {ts : List s.Table} (hx : s.Successful d x ts)
    (us : List s.Table) (t u : ℕ)
    (he : d.summary (s.future ts t) = d.summary (s.future us u)) :
    f (ofList ((d.labels (s.future ts t) d.start (s.level ts t)).flatMap
      (d.out (s.future us u)))) = 1 := by
  obtain ⟨hstate, hl⟩ := d.summary_exchange he d.start (s.level ts t)
  rw [s.finish, hx.closed, s.splice] at hstate
  rw [hl, d.labels_out, s.splice]
  obtain ⟨v, hv, hval⟩ := d.sound _ hstate.symm
  rw [← hval, ← mem_wordProblem, ← hs]
  refine ⟨ts.take t ++ us.drop u, toList.injective ?_⟩
  rw [hv, toList_map, toList_ofList]

/-- The record at a stage is a finite summary of its remaining sequence of tables. -/
theorem nonempty_chunkExchange (hs : s.language = wordProblem e)
    (mark : ∀ w : List Y, ∃ m : List (Option Y), erase m = w ∧
      ∀ (L : Type u) (ls : List L) (F : L → List (Option Y)), ls.flatMap F = m →
        (ls.filter fun a => 1 < (erase (F a)).length).Nodup)
    {D : ℕ} (hD : s.Bounded D) : Nonempty (ChunkExchange f d.Label d.Record D) := by
  choose ts good using fun w hw => s.exists_successful d hs w hw (mark w)
  refine ⟨fun w hw => s.chunks d hD (good w hw),
    fun w hw t => d.summary (s.future (ts w hw) t), ?_⟩
  intro x y hx hy t u he
  exact ⟨s.exchange_unit d hs (good x hx) (ts y hy) t u he,
    fun a _ ha => d.summary_short he a ha⟩

end Edt0lWordProblem.System
