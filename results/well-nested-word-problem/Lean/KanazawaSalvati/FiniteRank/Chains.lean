import KanazawaSalvati.RankThree.StableEnds
import KanazawaSalvati.RankThree.ForkBound
import Mathlib.Order.Preorder.Finite

/-!
Neutral chains on the fixed parameter interval [0,7]. At a presentation with
all slots occupied, a sufficiently small loss preserves the order of every
component. This statement also applies when the later presentation was
initially allowed to have empty or adjacent components.
-/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set Filter BigOperators
open scoped Topology

abbrev Slices (r : ℕ) (T : ℝ) := Icc (0 : ℝ) T → Layout 7 r

structure IsChain {r : ℕ} {T : ℝ} (γ : PlanePath) (S : Slices r T) : Prop where
  mass_eq : ∀ t, mass (S t).spans = 7 - t.val
  balance : ∀ t, displacement γ (S t).spans = 0
  nested : ∀ ⦃s t⦄, s ≤ t → cover (S t).spans ⊆ cover (S s).spans

def HasChain (r : ℕ) (γ : PlanePath) (T : ℝ) := ∃ S : Slices r T, IsChain γ S

/-- Every component and every internal gap has length greater than `d`. -/
def Wide {r : ℕ} (p : Layout 7 r) (d : ℝ) : Prop :=
  (∀ i, d < (p.spans i).length) ∧ ∀ i j, i < j → (p.spans i).2 + d < (p.spans j).1

theorem isOpen_wide (r : ℕ) (d : ℝ) : IsOpen {p : Layout 7 r | Wide p d} := by
  unfold Wide
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => ?_).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => ?_)
  · exact isOpen_lt continuous_const ((Layout.continuous_spans i).snd.sub (Layout.continuous_spans i).fst)
  · exact isOpen_lt ((Layout.continuous_spans i).snd.add continuous_const) (Layout.continuous_spans j).fst

theorem wide_mono {r : ℕ} {p : Layout 7 r} {d e : ℝ} (h : Wide p d) (he : e ≤ d) :
    Wide p e :=
  ⟨fun i => he.trans_lt (h.1 i), fun i j hij => by linarith [h.2 i j hij]⟩

/-- A nested layout cannot afford to lose an entire old component. With the
same number of slots, the surviving components have to match in order. -/
theorem match_layout {r : ℕ} (p q : Layout 7 r) (hp : Wide p 0)
    (hsub : cover q.spans ⊆ cover p.spans)
    (hsmall : ∀ i, mass p.spans - mass q.spans < (p.spans i).length) :
    ∀ i, (q.spans i).1 < (q.spans i).2 ∧
      (p.spans i).1 ≤ (q.spans i).1 ∧ (q.spans i).2 ≤ (p.spans i).2 := by
  classical
  have hs (i j : Fin r) (h : i < j) : (p.spans i).2 < (p.spans j).1 := by
    simpa using hp.2 i j h
  have host {j : Fin r} (hj : (q.spans j).1 < (q.spans j).2) :=
    span_contained_in_one p.spans hs hj (fun x hx => hsub ((mem_cover _ x).mpr ⟨j,hx⟩))
  have meets (i : Fin r) : ∃ j, ((p.spans i).carrier ∩ (q.spans j).carrier).Nonempty := by
    by_contra! hn
    let E : Unit → Span := fun _ => p.spans i
    have hEc : cover E = (p.spans i).carrier := by ext; simp [E]
    have hde : Disjoint (cover q.spans) (cover E) := by
      rw [hEc]
      refine Set.disjoint_left.mpr ?_
      intro x hx he
      obtain ⟨j,hj⟩ := (mem_cover _ _).mp hx
      exact Set.notMem_empty x (hn j ▸ (show x ∈ (p.spans i).carrier ∩ (q.spans j).carrier from ⟨he,hj⟩))
    have hse : cover (Sum.elim q.spans E) ⊆ cover p.spans := by
      rw [cover_sum,hEc]
      exact union_subset hsub (fun x hx => (mem_cover _ _).mpr ⟨i,hx⟩)
    have hedis : DisjointSpans E := fun j k h => False.elim (h (Subsingleton.elim j k))
    have hm := mass_mono (I := Sum.elim q.spans E) (J := p.spans)
      (fun v => Sum.rec q.valid_span (fun _ => p.valid_span i) v) p.valid_span
      (disjointSpans_sum q.disjoint hedis hde) p.disjoint hse
    have he : mass (Sum.elim q.spans E) = mass q.spans + (p.spans i).length := by
      simp [mass, Fintype.sum_sum_type, E]
    rw [he] at hm
    linarith [hsmall i]
  choose k x hx using meets
  have proper (i : Fin r) : (q.spans (k i)).1 < (q.spans (k i)).2 :=
    (hx i).2.1.trans_lt (hx i).2.2
  have inside (i : Fin r) :
      (p.spans i).1 ≤ (q.spans (k i)).1 ∧ (q.spans (k i)).2 ≤ (p.spans i).2 := by
    obtain ⟨j,hj⟩ := host (proper i)
    have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (p.disjoint hn) (hx i).1
        ⟨hj.1.trans (hx i).2.1,(hx i).2.2.trans_le hj.2⟩
    exact he ▸ hj
  have hk : StrictMono k := by
    intro i j hij
    by_contra! h
    rcases h.eq_or_lt with he | hlt
    · have hi := inside i
      have hj := inside j
      rw [he] at hj
      linarith [hs i j hij, proper i]
    · linarith [(inside i).2,(inside j).1,hs i j hij,q.order hlt,proper i,proper j]
  have he := hk.eq_id
  intro i
  simpa only [he, id_eq] using And.intro (proper i) (inside i)


/-- A saturated layout has some strictly positive common separation. -/
theorem exists_wide_pos {r : ℕ} {p : Layout 7 r} (h : Wide p 0) :
    ∃ d > 0, Wide p d := by
  have hp : ∀ᶠ d : ℝ in 𝓝 0, ∀ i, d < (p.spans i).length :=
    Filter.eventually_all.mpr fun i => gt_mem_nhds (h.1 i)
  have hg : ∀ᶠ d : ℝ in 𝓝 0, ∀ i j : Fin r, ∀ hij : i < j,
      (p.spans i).2 + d < (p.spans j).1 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      Filter.eventually_all.mpr fun hij =>
        (continuous_const.add continuous_id).continuousAt.eventually_lt
          (g := fun _ : ℝ => (p.spans j).1) continuousAt_const (h.2 i j hij)
  have hw : ∀ᶠ d : ℝ in 𝓝[>] 0, Wide p d :=
    (hp.and hg).filter_mono nhdsWithin_le_nhds
  exact (hw.and self_mem_nhdsWithin).exists.imp fun d hd => ⟨hd.2,hd.1⟩

/-- When a full-size normalized presentation exists, every layout of that
size representing this support is saturated. -/
theorem wide_of_equal_cover {r : ℕ} {p q : Layout 7 r} (hp : Wide p 0)
    (he : cover p.spans = cover q.spans) : Wide q 0 := by
  have hm : mass p.spans = mass q.spans :=
    displacement_ext id p.valid_span q.valid_span p.disjoint q.disjoint he
  have h := match_layout p q hp he.symm.subset (fun i => by simpa [hm] using hp.1 i)
  refine ⟨fun i => sub_pos.mpr (h i).1, fun i j hij => ?_⟩
  linarith [(h i).2.2,(h j).2.1,hp.2 i j hij]

theorem reduce_layout {r : ℕ} (p : Layout 7 (r+1)) (hp : ¬ Wide p 0) :
    ∃ q : Layout 7 r, cover q.spans = cover p.spans := by
  obtain ⟨ys,hlen,hv,_,ho,he⟩ := list_of_layout p
  obtain ⟨xs,hle,hpos,hsep,hcover⟩ := normalize_spans ys hv ho
  have hc := hcover.trans he
  have bound (s : Span) (hs : s ∈ xs) : 0 ≤ s.1 ∧ s.2 ≤ 7 :=
    subset_span_bound (q := (0,7)) (hpos s hs) (fun x hx =>
      p.cover_subset (hc ▸ mem_listCover.mpr ⟨s,hs,hx⟩))
  have hlen' : xs.length ≤ r := by
    by_contra! hh
    have heq : xs.length = r+1 := by omega
    let e : Fin (r+1) ≃o Fin xs.length := Fin.castOrderIso heq.symm
    let a (i : Fin (r+1)) := xs.get (e i)
    have ha (i : Fin (r+1)) := hpos _ (List.get_mem xs (e i))
    have hb (i : Fin (r+1)) := bound _ (List.get_mem xs (e i))
    have hs (i j : Fin (r+1)) (h : i < j) : (a i).2 < (a j).1 := separated_get hsep (e.strictMono h)
    let q := Layout.ofSpans (T := 7) a (fun i => (hb i).1) (fun i => (hb i).2)
      (fun i => (ha i).le) (fun i j h => (hs i j h).le)
    apply hp
    apply wide_of_equal_cover (p := q)
    · exact ⟨fun i => sub_pos.mpr (ha i),fun i j h => by change (a i).2 + 0 < (a j).1; simpa only [add_zero] using hs i j h⟩
    · apply Eq.trans _ hc
      ext x
      simp only [q, mem_cover, listCover]
      exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩, fun ⟨j,hj⟩ => ⟨e.symm j,by simpa [a] using hj⟩⟩
  obtain ⟨q,hq,_⟩ := exists_layout (T := 7) (by norm_num) xs hlen'
    (fun s hs => (hpos s hs).le) bound hsep.ordered
  exact ⟨q,hq.trans hc⟩

/-- Compactness is in the product of all time slices. No choice of
continuous endpoint coordinates is required at a collision. -/
theorem chain_limit {α : Type*} {l : Filter α} [l.NeBot] {r : ℕ} {T : ℝ}
    {A : α → Slices r T} {S : Slices r T} (hA : Tendsto A l (𝓝 S))
    {γ : PlanePath} (hc : Continuous γ)
    (hm : ∀ n t, mass (A n t).spans = 7 - t.val)
    (hb : ∀ t, Tendsto (fun n => displacement γ (A n t).spans) l (𝓝 0))
    (hn : ∀ n ⦃s t⦄, s ≤ t → cover (A n t).spans ⊆ cover (A n s).spans) :
    IsChain γ S := by
  have ht := tendsto_pi_nhds.mp hA
  refine ⟨fun t => ?_,fun t => ?_,fun {s t} hst => ?_⟩
  · exact tendsto_nhds_unique (((continuous_mass Layout.continuous_spans).tendsto _).comp (ht t))
      ((tendsto_const_nhds (x := 7-t.val)).congr fun n => (hm n t).symm)
  · exact tendsto_nhds_unique
      (((continuous_displacement hc Layout.continuous_spans).tendsto _).comp (ht t)) (hb t)
  · exact Layout.isClosed_subset.mem_of_tendsto ((ht t).prodMk_nhds (ht s))
      (.of_forall fun n => hn n hst)

/-- A rank bound on all times strictly before the endpoint extends to the
endpoint by compactness of the masses of its lower-rank covers. -/
theorem reduce_through_endpoint {r : ℕ} {T : ℝ} (hT : 0 < T)
    {γ : PlanePath} {S : Slices (r+1) T} (h : IsChain γ S)
    (hn : ∀ t : Icc (0:ℝ) T, t.val < T → ¬ Wide (S t) 0) : HasChain r γ T := by
  classical
  have choose_cover (t : Icc (0:ℝ) T) : ∃ p : Layout 7 r, cover p.spans = cover (S t).spans := by
    by_cases ht : t.val < T
    · exact reduce_layout _ (hn t ht)
    have he : t.val = T := le_antisymm t.prop.2 (le_of_not_gt ht)
    let K : Set (Layout 7 r) := {p | cover (S t).spans ⊆ cover p.spans}
    have hK : IsClosed K := by
      have eqK : K = {p | mass (cross (S t).spans p.spans) = mass (S t).spans} := by
        ext p; exact (mass_cross_eq_iff (S t).valid_span (S t).disjoint p.disjoint).symm
      rw [eqK]
      exact isClosed_eq (continuous_mass (fun i => continuous_clip continuous_const (Layout.continuous_spans i.2))) continuous_const
    have inside (u : Icc (0:ℝ) T) (hu : u.val < T) : ∃ p ∈ K, mass p.spans = 7-u.val := by
      obtain ⟨p,hp⟩ := reduce_layout _ (hn u hu)
      refine ⟨p,?_,(displacement_ext id p.valid_span (S u).valid_span p.disjoint (S u).disjoint hp).trans (h.mass_eq u)⟩
      change cover (S t).spans ⊆ cover p.spans
      rw [hp]; exact h.nested (show u.val ≤ t.val by rw [he]; exact hu.le)
    -- The possible masses of lower-rank covers of the final slice form a
    -- compact set. It contains 7-u for every u < T, hence also 7-T.
    let μ := fun p : Layout 7 r => mass p.spans
    have hclosed := (hK.isCompact.image (continuous_mass Layout.continuous_spans : Continuous μ)).isClosed
    have hmass : Ioc (7-T) 7 ⊆ μ '' K := by
      intro m hm
      let u : Icc (0:ℝ) T := ⟨7-m, by linarith [hm.2], by linarith [hm.1]⟩
      obtain ⟨p,hp,hmp⟩ := inside u (by change 7-m < T; linarith [hm.1])
      exact ⟨p,hp,by change mass p.spans = m; change mass p.spans = 7-(7-m) at hmp; linarith⟩
    have hcc := hclosed.closure_subset_iff.mpr hmass
    rw [closure_Ioc (by linarith : 7-T ≠ 7)] at hcc
    obtain ⟨p,hp,hmp⟩ := hcc (left_mem_Icc.mpr (by linarith))
    refine ⟨p,(cover_eq_of_subset_mass (S t).valid_span p.valid_span (S t).disjoint p.disjoint hp ?_).symm⟩
    change mass p.spans = 7-T at hmp
    rw [h.mass_eq,he,hmp]
  choose P hP using choose_cover
  have eqD {E : Type} [AddCommGroup E] (f : ℝ → E) (t : Icc (0:ℝ) T) :=
    displacement_ext f (P t).valid_span (S t).valid_span (P t).disjoint (S t).disjoint (hP t)
  exact ⟨P,fun t => (eqD id t).trans (h.mass_eq t),fun t => (eqD γ t).trans (h.balance t),
    fun {s t} hst => by rw [hP,hP]; exact h.nested hst⟩


/-- Nested families of layouts with prescribed mass at every time. -/
def ShapeChains (r : ℕ) (T : ℝ) : Set (Slices r T) := {S |
    (∀ t, mass (S t).spans = 7 - t.val) ∧
    ∀ s t, s ≤ t → cover (S t).spans ⊆ cover (S s).spans}

theorem isClosed_shapeChains (r : ℕ) (T : ℝ) : IsClosed (ShapeChains r T) := by
  have ev (t : Icc (0:ℝ) T) : Continuous (fun S : Slices r T => S t) := continuous_apply t
  dsimp only [ShapeChains]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun t => isClosed_eq
      ((continuous_mass Layout.continuous_spans).comp (continuous_apply t)) continuous_const).inter
      (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        (Layout.isClosed_subset (T := 7) (r := r)).preimage ((ev t).prodMk (ev s)))

/-- Without a lower-rank chain, finitely many observation times distinguish
every nested, unit-loss family: either its imbalance exceeds a common positive
tolerance, or a uniformly separated layout occurs with time still to run. -/
theorem finite_wide_times {r : ℕ} {T : ℝ} (hT : 0 < T) {B : PlanePath}
    (hc : Continuous B) (hn : ¬ HasChain r B T) :
    ∃ d > 0, ∃ times : Finset (Icc (0 : ℝ) T), ∀ S : Slices (r+1) T,
      (∀ t, mass (S t).spans = 7 - t.val) →
      (∀ ⦃s t⦄, s ≤ t → cover (S t).spans ⊆ cover (S s).spans) →
      (∀ t ∈ times, ‖displacement B (S t).spans‖ ≤ d) →
      ∃ t ∈ times, t.val + d < T ∧ Wide (S t) d := by
  classical
  have ev (t : Icc (0:ℝ) T) : Continuous (fun S : Slices (r+1) T => S t) := continuous_apply t
  let Test := Icc (0 : ℝ) T × {d : ℝ // 0 < d}
  let U (i : Test) : Set (Slices (r+1) T) := {S | i.2.val < ‖displacement B (S i.1).spans‖ ∨
    i.1.val + i.2.val < T ∧ Wide (S i.1) i.2.val}
  have hop (i : Test) : IsOpen (U i) := by
    have hd := ((continuous_displacement hc Layout.continuous_spans).comp
      (ev i.1)).norm
    change IsOpen ({S : Slices (r+1) T | i.2.val < ‖displacement B (S i.1).spans‖} ∪
      {S : Slices (r+1) T | i.1.val + i.2.val < T ∧ Wide (S i.1) i.2.val})
    refine (isOpen_lt continuous_const hd).union ?_
    by_cases ht : i.1.val + i.2.val < T
    · simp only [ht, true_and]
      exact (isOpen_wide (r+1) i.2.val).preimage (ev i.1)
    · simp [ht]
  have hcov : ShapeChains (r+1) T ⊆ ⋃ i, U i := by
    intro S hS
    apply mem_iUnion.mpr
    by_cases hbal : ∀ t, displacement B (S t).spans = 0
    · have hchain : IsChain B S := ⟨hS.1,hbal,fun {s t} => hS.2 s t⟩
      have hwide : ∃ t : Icc (0:ℝ) T, t.val < T ∧ Wide (S t) 0 := by
        by_contra! ha
        exact hn (reduce_through_endpoint hT hchain ha)
      obtain ⟨t, ht, h⟩ := hwide
      obtain ⟨d, hd, hw⟩ := exists_wide_pos h
      let e := min d ((T-t.val)/2)
      exact ⟨⟨t, e, lt_min hd (by linarith)⟩, Or.inr ⟨by dsimp [e]; linarith [min_le_right d ((T-t.val)/2)],
        wide_mono hw (min_le_left ..)⟩⟩
    · push Not at hbal
      obtain ⟨t, ht⟩ := hbal
      have hp := norm_pos_iff.mpr ht
      exact ⟨⟨t, ‖displacement B (S t).spans‖ / 2, half_pos hp⟩, Or.inl (half_lt_self hp)⟩
  obtain ⟨f,hf⟩ := (isClosed_shapeChains (r+1) T).isCompact.elim_finite_subcover U hop hcov
  let base : Test := (⟨0,le_rfl,hT.le⟩,⟨1,zero_lt_one⟩)
  obtain ⟨j,_,hmin⟩ := (insert base f).exists_min_image (fun i => i.2.val)
    (Finset.insert_nonempty base f)
  refine ⟨j.2.val,j.2.prop,f.image Prod.fst,fun S hm hs hb => ?_⟩
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hf (show S ∈ ShapeChains (r+1) T from ⟨hm,fun _ _ h => hs h⟩))
  have hi' := Finset.mem_image_of_mem Prod.fst hi
  have hd := hmin i (Finset.mem_insert_of_mem hi)
  rcases h with h | ⟨ht,hw⟩
  · exact ((hb i.1 hi').trans hd).not_gt h |>.elim
  · exact ⟨i.1,hi',by linarith,wide_mono hw hd⟩

end WellNestedWordProblem.MCFG.FiniteRank

