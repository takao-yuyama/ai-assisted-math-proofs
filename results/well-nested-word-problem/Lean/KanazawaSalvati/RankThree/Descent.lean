import KanazawaSalvati.RankThree.TimedWalk
import KanazawaSalvati.RankThree.LiveOrder
import KanazawaSalvati.RankThree.ForkBound

/-!
Read a literal derivation backwards along its larger child. One insertion
costs at most three letter times. The circular-live-order bound controls
every binary loss while the parent is near full.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set List MeasureTheory BigOperators

private theorem sum_get {E : Type*} [AddCommMonoid E] {X : Type*} (f : X → E) (xs : List X) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length+1), f ((x :: xs).get i)) = _
    rw [Fin.sum_univ_succ]
    simp

def TimeGrid.cellFamily {N : ℕ} (g : TimeGrid N) (u : WellNestedMCFG.Word (Fin N)) (i : Fin u.length) : Span :=
  g.cell (u.get i)

theorem TimeGrid.cover_cells {N : ℕ} (g : TimeGrid N) (u : WellNestedMCFG.Word (Fin N)) :
    cover (g.cellFamily u) = g.positions u := by
  ext x
  simp only [mem_cover, TimeGrid.cellFamily, g.mem_positions]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨u.get i,List.get_mem _ _,hi⟩
  · rintro ⟨i,hi,hx⟩
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hi
    exact ⟨k,hx⟩

theorem TimeGrid.disjoint_cellFamily {N : ℕ} (g : TimeGrid N) {u : WellNestedMCFG.Word (Fin N)}
    (hu : u.Pairwise (· < ·)) : DisjointSpans (g.cellFamily u) := by
  intro i j h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact g.cells_disjoint (ne_of_lt (List.pairwise_iff_get.mp hu i j hlt))
  · exact g.cells_disjoint (ne_of_gt (List.pairwise_iff_get.mp hu j i hgt))

theorem TimeGrid.layout_mass_value {N r : ℕ} (g : TimeGrid N) {u : WellNestedMCFG.Word (Fin N)}
    {P : Layout 7 r} (hP : cover P.spans = g.positions u) (hu : u.Pairwise (· < ·)) :
    mass P.spans = value (fun i => (g.cell i).length) u := by
  have h := displacement_ext id P.valid_span (fun i => g.cell_valid (u.get i))
    P.disjoint (g.disjoint_cellFamily hu) (hP.trans (g.cover_cells u).symm)
  exact h.trans (sum_get (fun i => (g.cell i).length) u)

namespace TimedWalk

variable {h : ℝ} {a b : ℝ × ℝ} (W : TimedWalk h 0 7 a b)

noncomputable def vertices (t : ℝ) : ℝ × ℝ := by
  classical
  exact if hj : ∃ j ≤ W.word.length, W.time j = t then W.point (Classical.choose hj) else 0

theorem vertices_time {j : ℕ} (hj : j ≤ W.word.length) :
    W.vertices (W.time j) = W.point j := by
  classical
  have hj' : ∃ k ≤ W.word.length, W.time k = W.time j := ⟨j,hj,rfl⟩
  unfold vertices
  rw [dite_eq_left hj']
  obtain ⟨hk,he⟩ := Classical.choose_spec hj'
  have hkj := W.time_strict.injOn (show Classical.choose hj' ∈ Icc 0 W.word.length from ⟨Nat.zero_le _,hk⟩)
    (show j ∈ Icc 0 W.word.length from ⟨Nat.zero_le _,hj⟩) he
  rw [hkj]

theorem displacement_vertices {r : ℕ} {u : WellNestedMCFG.Word (Fin W.word.length)}
    {P : Layout 7 r} (hP : cover P.spans = W.grid.positions u) (hu : u.Pairwise (· < ·)) :
    displacement W.vertices P.spans =
      h • value (fun i : Fin W.word.length => realWeight (W.word.get i)) u := by
  rw [displacement_ext W.vertices P.valid_span (fun i => W.grid.cell_valid (u.get i)) P.disjoint
    (W.grid.disjoint_cellFamily hu) (hP.trans (W.grid.cover_cells u).symm)]
  unfold displacement value
  rw [← sum_get (fun i : Fin W.word.length => realWeight (W.word.get i)) u, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let j := u.get i
  change W.vertices (W.time (j.val+1)) - W.vertices (W.time j.val) = _
  rw [W.vertices_time (Nat.succ_le_of_lt j.isLt),W.vertices_time j.isLt.le]
  exact W.pointStep j.val j.isLt

theorem displacement_error {r : ℕ} {γ : PlanePath} {η : ℝ}
    (hclose : ∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ η)
    {P : Layout 7 r} (hend : ∀ i, ∃ a b : ℕ, a ≤ b ∧ b ≤ W.word.length ∧
      P.spans i = (W.time a,W.time b)) :
    ‖displacement γ P.spans - displacement W.vertices P.spans‖ ≤ 2 * r * η := by
  unfold displacement
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin r, (η+η) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨m,n,hm,hn,hes⟩ := hend i
      rw [hes,W.vertices_time (hm.trans hn),W.vertices_time hn]
      have he : γ (W.time n) - γ (W.time m) - (W.point n - W.point m) =
          (W.point m - γ (W.time m)) - (W.point n - γ (W.time n)) := by abel
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (hclose m (hm.trans hn)) (hclose n hn))
    _ = _ := by simp; ring

def packets : WellNestedMCFG.Language (Fin W.word.length) :=
  {u | (u.map W.word.get).Perm [0,1,2]}

theorem tuple_neutral {r : ℕ} {ws : WellNestedMCFG.Tuple (Fin W.word.length)}
    (hw : TupleClosure W.packets r ws) :
    value (fun i : Fin W.word.length => realWeight (W.word.get i)) ws.flatten = 0 := by
  apply hw.neutral (fun i => realWeight (W.word.get i))
  intro u hu
  have hm := perm_abc_mem_mix hu
  have hv : u.map W.word.get ∈ kernel mixWeight := by rwa [mix_kernel]
  change value (fun i => realWeight (W.word.get i)) u = 0
  rw [show value (fun i => realWeight (W.word.get i)) u =
    value realWeight (u.map W.word.get) by simp [value,List.map_map,Function.comp_def],
    value_realWeight,show value mixWeight (u.map W.word.get) = 0 from hv,map_zero]

end TimedWalk

structure TailPath (γ : PlanePath) (δ ε : ℝ) (r : ℕ) where
  node : ℕ → Layout 7 r
  empty : ∃ n, mass (node n).spans = 0
  nested : ∀ n, cover (node (n+1)).spans ⊆ cover (node n).spans
  balance : ∀ n, ‖displacement γ (node n).spans‖ ≤ ε
  step : ∀ n, 7 - mass (node n).spans ≤ δ →
    mass (node n).spans - mass (node (n+1)).spans ≤ ε

namespace TailPath

def cons {γ : PlanePath} {δ ε : ℝ} {r : ℕ} (Q : TailPath γ δ ε r)
    (P : Layout 7 r) (hsub : cover (Q.node 0).spans ⊆ cover P.spans)
    (hbal : ‖displacement γ P.spans‖ ≤ ε)
    (hstep : 7 - mass P.spans ≤ δ → mass P.spans - mass (Q.node 0).spans ≤ ε) :
    TailPath γ δ ε r where
  node := fun n => Nat.casesOn n P Q.node
  empty := by
    obtain ⟨n,hn⟩ := Q.empty
    exact ⟨n+1,hn⟩
  nested := fun n => Nat.casesOn n hsub Q.nested
  balance := fun n => Nat.casesOn n hbal Q.balance
  step := fun n => Nat.casesOn n hstep Q.step

end TailPath

theorem smallStepPath_of_derivation_rank {r : ℕ} {h η τ δ ε K : ℝ} {z : ℝ × ℝ}
    (W : TimedWalk h 0 7 z z) (γ : PlanePath) (hε : 0 ≤ ε)
    (hclose : ∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ η)
    (htime : ∀ j < W.word.length, W.time (j+1)-W.time j ≤ τ)
    (hb : K * (2 * r * η) ≤ ε) (hb' : 2 * r * η ≤ ε) (ht : 3 * τ ≤ ε)
    (hcut : ∀ (p : Layout 7 r) (a : CircularArc), 7 - mass p.spans ≤ δ →
      mass (cross p.spans a.spans) ≤ mass p.spans / 2 →
      ‖displacement γ (cross p.spans a.spans)‖ ≤ 2 * r * η →
      mass (cross p.spans a.spans) ≤ K * ‖displacement γ (cross p.spans a.spans)‖)
    (hK : 0 ≤ K) (hw : W.word ∈ concatA r) : Nonempty (SmallStepPath r γ δ ε) := by
  have node_exists {ws} (h : TupleClosure W.packets r ws) (hp : Placed ws) :
      ∃ P : Layout 7 r, cover P.spans = W.grid.positions ws.flatten ∧
        ‖displacement γ P.spans‖ ≤ 2 * r * η := by
    obtain ⟨P,hP,hend⟩ := placed_layout W.grid h.arity.le hp
    have hz := W.displacement_vertices hP hp.2
    rw [W.tuple_neutral h,smul_zero] at hz
    refine ⟨P,hP,?_⟩
    have he := W.displacement_error hclose hend
    rw [hz,sub_zero] at he
    exact he
  have ⟨ws,hflat,hd⟩ := positioned_root hw
  have path_exists {ws} (h : TupleClosure W.packets r ws) (hp : Placed ws) :
      ∃ Q : TailPath γ δ ε r, cover (Q.node 0).spans = W.grid.positions ws.flatten ∧
        ‖displacement γ (Q.node 0).spans‖ ≤ 2 * r * η := by
    induction h with
    | empty =>
      obtain ⟨P,hP,hbal⟩ := node_exists .empty hp
      have hcov : cover P.spans = ∅ := by simpa using hP
      have hm0 : mass P.spans = 0 := by
        rw [← volumeReal_cover P.spans P.valid_span P.disjoint,hcov]
        simp
      exact ⟨⟨fun _ => P,⟨0,hm0⟩,fun _ => Set.Subset.rfl,fun _ => hbal.trans hb',
        fun _ _ => by linarith⟩,hP,hbal⟩
    | @letter us sides h hs hm ih =>
      obtain ⟨P,hP,hbal⟩ := node_exists (.letter sides h hs hm) hp
      have hlen := hs.trans h.arity.symm
      have hpu := hp.letter hlen
      obtain ⟨Q,hQ,hbQ⟩ := ih hpu
      have hsub : cover (Q.node 0).spans ⊆ cover P.spans := by
        rw [hQ,hP]
        exact W.grid.positions_mono (flatten_surround_sublist hlen).subset
      have hstep : mass P.spans - mass (Q.node 0).spans ≤ ε := by
        rw [W.grid.layout_mass_value hP hp.2,W.grid.layout_mass_value hQ hpu.2,
          value_surround _ hlen,add_sub_cancel_right]
        have hlength : (sideWord sides).length = 3 := by
          have hpkt : ((sideWord sides).map W.word.get).Perm [0,1,2] := hm
          simpa only [List.length_map,List.length_cons,List.length_nil] using hpkt.length_eq
        have hval (u : WellNestedMCFG.Word (Fin W.word.length)) :
            value (fun i => (W.grid.cell i).length) u ≤ u.length * τ := by
          induction u with
          | nil => simp
          | cons i u ih =>
            rw [value_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
            exact (add_le_add (htime i.val i.isLt) ih).trans_eq (add_comm _ _)
        exact (hval _).trans (by rw [hlength]; simpa using ht)
      exact ⟨Q.cons P hsub (hbal.trans hb') (fun _ => hstep),hP,hbal⟩
    | @binary us vs ws i hu hv hi hreg hout ihu ihv =>
      obtain ⟨P,hP,hbal⟩ := node_exists (.binary i hu hv hi hreg hout) hp
      have hplaced := (hp.regroup hreg).insert_children
      obtain ⟨U,hU,hbU⟩ := ihu hplaced.1
      obtain ⟨V,hV,hbV⟩ := ihv hplaced.2
      obtain ⟨ai,ao,hI,hO⟩ := binary_sectors W.grid hreg hp P hP
      rw [← hU] at hO
      rw [← hV] at hI
      have hm : mass P.spans = mass (U.node 0).spans + mass (V.node 0).spans := by
        rw [W.grid.layout_mass_value hP hp.2,W.grid.layout_mass_value hU hplaced.1.2,
          W.grid.layout_mass_value hV hplaced.2.2,hreg.flatten_eq,
          value_perm _ (flatten_insertTuple_perm _ _ _),value_append]
      have covers (a : CircularArc) (Q : TailPath γ δ ε r)
          (hq : cover (cross P.spans a.spans) = cover (Q.node 0).spans) :
          mass (cross P.spans a.spans) = mass (Q.node 0).spans ∧
          displacement γ (cross P.spans a.spans) = displacement γ (Q.node 0).spans := by
        have hd := disjoint_cross P.disjoint a.disjoint
        exact ⟨displacement_ext id (fun _ => Span.valid_clip _ _) (Q.node 0).valid_span hd
            (Q.node 0).disjoint hq,
          displacement_ext γ (fun _ => Span.valid_clip _ _) (Q.node 0).valid_span hd
            (Q.node 0).disjoint hq⟩
      have fork (A B : TailPath γ δ ε r) (a : CircularArc)
          (hA : cover (A.node 0).spans ⊆ cover P.spans)
          (hB : cover (cross P.spans a.spans) = cover (B.node 0).spans)
          (hm' : mass P.spans = mass (A.node 0).spans + mass (B.node 0).spans)
          (hle : mass (B.node 0).spans ≤ mass (A.node 0).spans)
          (hbalB : ‖displacement γ (B.node 0).spans‖ ≤ 2 * r * η) :
          ∃ Q : TailPath γ δ ε r, cover (Q.node 0).spans = W.grid.positions ws.flatten ∧
            ‖displacement γ (Q.node 0).spans‖ ≤ 2 * r * η := by
        refine ⟨A.cons P hA (hbal.trans hb') (fun hd => ?_),hP,hbal⟩
        obtain ⟨hcm,hcd⟩ := covers a B hB
        have hcut' := hcut P a hd (by rw [hcm]; linarith) (hcd.symm ▸ hbalB)
        rw [hcm,hcd] at hcut'
        have hcost := hcut'.trans ((mul_le_mul_of_nonneg_left hbalB hK).trans hb)
        linarith
      have hsubA : cover (U.node 0).spans ⊆ cover P.spans := by rw [← hO,cover_cross]; exact inter_subset_left
      have hsubB : cover (V.node 0).spans ⊆ cover P.spans := by rw [← hI,cover_cross]; exact inter_subset_left
      rcases le_total (mass (V.node 0).spans) (mass (U.node 0).spans) with hh | hh
      · exact fork U V ai hsubA hI hm hh hbV
      · exact fork V U ao hsubB hO (hm.trans (add_comm _ _)) hh hbU
  obtain ⟨Q,hQ,_⟩ := path_exists hd (placed_full hflat)
  have hcov : cover (Q.node 0).spans = Ico 0 7 := by
    rw [hQ,hflat]
    have h := W.grid.positions_of_window (List.finRange W.word.length) 0
      (by simp) (fun i => by simp [i.isLt])
    simpa [W.grid.start, W.grid.finish] using h
  have hfull : mass (Q.node 0).spans = 7 := by
    rw [← volumeReal_cover (Q.node 0).spans (Q.node 0).valid_span (Q.node 0).disjoint,hcov]
    simp [measureReal_def, Real.volume_Ico]
  exact ⟨⟨Q.node,hfull,Q.empty,Q.nested,Q.balance,Q.step⟩⟩

theorem smallStepPath_of_derivation {h η τ δ ε : ℝ} {z : ℝ × ℝ}
    (W : TimedWalk h 0 7 z z) (f : Profile) (hε : 0 ≤ ε)
    (hclose : ∀ j ≤ W.word.length, ‖W.point j - curve f (W.time j)‖ ≤ η)
    (htime : ∀ j < W.word.length, W.time (j+1)-W.time j ≤ τ)
    (hb : 18 * η ≤ ε) (hb' : 6 * η ≤ ε) (ht : 3 * τ ≤ ε)
    (hcut : ∀ (p : Layout 7 3) (a : CircularArc), 7 - mass p.spans ≤ δ →
      mass (cross p.spans a.spans) ≤ mass p.spans / 2 →
      ‖displacement (curve f) (cross p.spans a.spans)‖ ≤ 6*η →
      mass (cross p.spans a.spans) ≤ 3 * ‖displacement (curve f) (cross p.spans a.spans)‖)
    (hw : W.word ∈ concatA 3) : Nonempty (SmallStepPath 3 (curve f) δ ε) := by
  apply smallStepPath_of_derivation_rank W (curve f) hε hclose htime (K := 3)
  · norm_num
    linarith only [hb]
  · norm_num
    exact hb'
  · exact ht
  · intro p a hp hl he
    exact hcut p a hp hl (by norm_num at he; exact he)
  · norm_num
  · exact hw

end WellNestedWordProblem.MCFG.RankThree
