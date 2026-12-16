import KanazawaSalvati.FiniteRank.ObservationWindow
import KanazawaSalvati.FiniteRank.Interpolation

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set

/-- Linear interpolation of exact observations on a refined grid preserves
the endpoints of the chosen old window. Its balance error is at most MΔ. -/
theorem interpolated_window_of_refinement {r : ℕ} {T d Δ M : ℝ}
    {D : Finset (Icc (0:ℝ) T)} {hd : 0 < d} {room : ∀ t ∈ D, t.val+d < T}
    (g : WindowGrid D hd room Δ) (P : g.times → Layout 7 r) {γ : PlanePath}
    (obs : ObservesWithin γ 0 P) (hM : 0 ≤ M)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖γ x-γ y‖ ≤ M*|x-y|)
    (s : D) (wide : Wide (P ⟨s.val,g.extend (mem_windowEnds_left hd room s)⟩) (3*d)) :
    ∃ W : StableEnds (fun _ => 0) r s.val.val (s.val.val+d),
      W.spans ⟨s.val.val,le_rfl,by linarith⟩ = (P ⟨s.val,g.extend (mem_windowEnds_left hd room s)⟩).spans ∧
      W.spans ⟨s.val.val+d,by linarith,le_rfl⟩ =
        (P ⟨rightTime hd room s,g.extend (mem_windowEnds_right hd room s)⟩).spans ∧
      ∀ u, ‖displacement γ (W.spans u)‖ ≤ M*Δ := by
  let node (j : ℕ) : g.times := if h : j ≤ g.n then g.node s j h else g.node s g.n le_rfl
  have val (j : ℕ) (h : j ≤ g.n) : (node j).val.val = g.clock s j := by
    dsimp only [node]; rw [dite_eq_left h]; exact g.node_time s j h
  have start : node 0 = ⟨s.val,g.extend (mem_windowEnds_left hd room s)⟩ :=
    Subtype.ext (Subtype.ext (by simpa [WindowGrid.clock] using val 0 (Nat.zero_le _)))
  have finish : node g.n = ⟨rightTime hd room s,g.extend (mem_windowEnds_right hd room s)⟩ :=
    Subtype.ext (Subtype.ext ((val g.n le_rfl).trans (g.clock_last s)))
  have clock0 : g.clock s 0 = s.val.val := by simp [WindowGrid.clock]
  have clockN := g.clock_last s
  have mon := g.clock_mono s
  obtain ⟨W,atNode,err⟩ := interpolate_window g.positive (g.clock s) mon (fun j => P (node j)) hM lip
    (fun j _ => g.clock_mesh s j)
    (fun j hj => by rw [← val j hj]; exact sub_eq_zero.mp (abs_nonpos_iff.mp (obs.1 _)))
    (fun j _ => norm_le_zero_iff.mp (obs.2.1 _))
    (by rw [start,clock0,clockN]; simpa using wide)
    (fun j k hjk hk => obs.2.2 _ _ (show (node j).val.val ≤ (node k).val.val by
      rw [val j (hjk.trans hk),val k hk]; exact mon.monotone hjk))
  let meets (a b : ℝ) (p z : Layout 7 r) := ∃ hab : a ≤ b, ∃ W : StableEnds (fun _ => 0) r a b,
    W.spans ⟨a,le_rfl,hab⟩ = p.spans ∧ W.spans ⟨b,hab,le_rfl⟩ = z.spans ∧
    ∀ u, ‖displacement γ (W.spans u)‖ ≤ M*Δ
  have result : meets (g.clock s 0) (g.clock s g.n) (P (node 0)) (P (node g.n)) :=
    ⟨mon.monotone (Nat.zero_le _),W,atNode 0 (Nat.zero_le _),atNode _ le_rfl,err⟩
  rw [clock0,clockN,start,finish] at result
  obtain ⟨_,W,hw⟩ := result
  exact ⟨W,hw⟩

end WellNestedWordProblem.MCFG.FiniteRank
