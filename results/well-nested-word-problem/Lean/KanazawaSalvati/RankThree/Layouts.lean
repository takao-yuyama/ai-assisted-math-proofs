import KanazawaSalvati.RankThree.Intervals

/-!
A layout of width r is an ordered list of r spans. Empty spans and adjacent
spans are allowed. The compactness argument keeps these representations
while its inclusion relation is on the actual half-open supports.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set Filter BigOperators
open scoped Topology

theorem cover_sum {ι κ : Type*} (I : ι → Span) (J : κ → Span) :
    cover (Sum.elim I J) = cover I ∪ cover J := by
  ext x
  simp [Sum.exists]

theorem disjointSpans_sum {ι κ : Type*} {I : ι → Span} {J : κ → Span}
    (hi : DisjointSpans I) (hj : DisjointSpans J) (h : Disjoint (cover I) (cover J)) :
    DisjointSpans (Sum.elim I J) := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl k => exact hi (fun e => hab (congrArg Sum.inl e))
    | inr j =>
      exact h.mono (fun x hx => (mem_cover I x).mpr ⟨i, hx⟩)
        (fun x hx => (mem_cover J x).mpr ⟨j, hx⟩)
  | inr j =>
    cases b with
    | inl i =>
      exact h.symm.mono (fun x hx => (mem_cover J x).mpr ⟨j, hx⟩)
        (fun x hx => (mem_cover I x).mpr ⟨i, hx⟩)
    | inr k => exact hj (fun e => hab (congrArg Sum.inr e))

theorem displacement_union {ι κ μ E : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [AddCommGroup E] (f : ℝ → E) {I : ι → Span} {J : κ → Span} {K : μ → Span}
    (hI : ∀ i, (I i).Valid) (hJ : ∀ j, (J j).Valid) (hK : ∀ k, (K k).Valid)
    (hi : DisjointSpans I) (hj : DisjointSpans J) (hk : DisjointSpans K)
    (hd : Disjoint (cover I) (cover J)) (hu : cover K = cover I ∪ cover J) :
    displacement f K = displacement f I + displacement f J := by
  rw [displacement_ext f hK (fun j => Sum.rec hI hJ j) hk (disjointSpans_sum hi hj hd)
    (hu.trans (cover_sum I J).symm)]
  exact Fintype.sum_sum_type _

theorem continuous_mass {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {I : X → ι → Span} (hc : ∀ i, Continuous (fun x => I x i)) :
    Continuous (fun x => mass (I x)) := by
  unfold mass Span.length
  exact continuous_finsetSum _ fun i _ => (hc i).snd.sub (hc i).fst

theorem continuous_displacement {ι X E : Type*} [Fintype ι] [TopologicalSpace X]
    [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    {I : X → ι → Span} (hc : ∀ i, Continuous (fun x => I x i)) :
    Continuous (fun x => displacement f (I x)) := by
  unfold displacement
  exact continuous_finsetSum _ fun i _ => (hf.comp (hc i).snd).sub (hf.comp (hc i).fst)

theorem continuous_clip {X : Type*} [TopologicalSpace X] {p q : X → Span}
    (hp : Continuous p) (hq : Continuous q) : Continuous (fun x => (p x).clip (q x)) := by
  unfold Span.clip
  fun_prop

abbrev Cut (T : ℝ) := Icc (0 : ℝ) T

def Layout.Valid {T : ℝ} {r : ℕ} (p : Fin r → Cut T × Cut T) : Prop :=
  (∀ i, (p i).1.val ≤ (p i).2.val) ∧
    ∀ i j, i < j → (p i).2.val ≤ (p j).1.val

abbrev Layout (T : ℝ) (r : ℕ) := {p : Fin r → Cut T × Cut T // Layout.Valid p}

namespace Layout

variable {T : ℝ} {r : ℕ}

def spans (p : Layout T r) (i : Fin r) : Span := ((p.val i).1.val, (p.val i).2.val)

theorem valid_span (p : Layout T r) (i : Fin r) : (p.spans i).Valid := p.property.1 i

theorem order (p : Layout T r) {i j : Fin r} (h : i < j) :
    (p.spans i).2 ≤ (p.spans j).1 := p.property.2 i j h

theorem disjoint (p : Layout T r) : DisjointSpans p.spans := by
  intro i j h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact disjoint_of_order (p.order hlt)
  · exact (disjoint_of_order (p.order hgt)).symm

theorem lower (p : Layout T r) (i : Fin r) : 0 ≤ (p.spans i).1 := (p.val i).1.prop.1

theorem upper (p : Layout T r) (i : Fin r) : (p.spans i).2 ≤ T := (p.val i).2.prop.2

theorem cover_subset (p : Layout T r) : cover p.spans ⊆ Ico 0 T := by
  rintro x hx
  obtain ⟨i, h⟩ := (mem_cover p.spans x).mp hx
  exact ⟨(p.lower i).trans h.1, h.2.trans_le (p.upper i)⟩

theorem continuous_spans (i : Fin r) : Continuous (fun p : Layout T r => p.spans i) := by
  unfold spans
  have h := (continuous_apply i).comp (continuous_subtype_val :
    Continuous (fun p : Layout T r => p.val))
  exact (continuous_subtype_val.comp h.fst).prodMk (continuous_subtype_val.comp h.snd)

theorem isClosed_valid : IsClosed {p : Fin r → Cut T × Cut T | Layout.Valid p} := by
  unfold Layout.Valid
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun i => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  · exact continuous_subtype_val.comp (continuous_apply i).fst
  · exact continuous_subtype_val.comp (continuous_apply i).snd
  · exact isClosed_iInter fun _ => isClosed_le
      (continuous_subtype_val.comp (continuous_apply i).snd)
      (continuous_subtype_val.comp (continuous_apply j).fst)

instance instCompactSpace : CompactSpace (Layout T r) :=
  isCompact_iff_compactSpace.mp isClosed_valid.isCompact

theorem isClosed_subset : IsClosed {pq : Layout T r × Layout T r |
    cover pq.1.spans ⊆ cover pq.2.spans} := by
  have he : {pq : Layout T r × Layout T r | cover pq.1.spans ⊆ cover pq.2.spans} =
    {pq | mass (cross pq.1.spans pq.2.spans) = mass pq.1.spans} := by
    ext ⟨p,q⟩
    exact (mass_cross_eq_iff p.valid_span p.disjoint q.disjoint).symm
  rw [he]
  apply isClosed_eq
  · apply continuous_mass
    intro ⟨i,j⟩
    exact continuous_clip ((continuous_spans i).comp continuous_fst) ((continuous_spans j).comp continuous_snd)
  · exact (continuous_mass continuous_spans).comp continuous_fst

def ofSpans (I : Fin r → Span) (hlo : ∀ i, 0 ≤ (I i).1) (hhi : ∀ i, (I i).2 ≤ T)
    (hv : ∀ i, (I i).Valid) (ho : ∀ i j, i < j → (I i).2 ≤ (I j).1) : Layout T r :=
  ⟨fun i => (⟨(I i).1, hlo i, (hv i).trans (hhi i)⟩, ⟨(I i).2, (hlo i).trans (hv i), hhi i⟩), hv, ho⟩

@[simp] theorem spans_ofSpans (I : Fin r → Span) (hlo hhi hv ho) :
    (ofSpans (T := T) I hlo hhi hv ho).spans = I := by
  funext i
  rfl

end Layout

end WellNestedWordProblem.MCFG.RankThree
