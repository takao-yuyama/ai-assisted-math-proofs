import KanazawaSalvati.FiniteRank.RationalPieces
import KanazawaSalvati.FiniteRank.RationalFormula

/-! Evaluating a rational polygon on closed cells, including shared knots and
both endpoints of the reading interval. -/

namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set

/-- Around any real observation point, choose a valid rational affine formula
and rational closed-cell bounds. The observation may coincide with either bound. -/
theorem RationalPolygon.rational_cell_at {γ : ℝ → Plane} (h : RationalPolygon γ)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 7) :
    ∃ (l u : ℚ) (m b : ℚ × ℚ), 0 ≤ l ∧ l < u ∧ u ≤ 7 ∧ x ∈ Icc (l:ℝ) (u:ℝ) ∧
      ∀ t ∈ Icc (l:ℝ) (u:ℝ), γ t = (t*m.1+b.1, t*m.2+b.2) := by
  obtain ⟨K,rat,pieces⟩ := h.closed_pieces
  obtain ⟨a,ha,c,hc,⟨l,rl⟩,⟨u,ru⟩,hac,inside,clear⟩ := rational_knot_cell K rat hx
  obtain ⟨_,_,⟨⟨m₁,hm₁⟩,⟨m₂,hm₂⟩⟩,⟨⟨b₁,hb₁⟩,⟨b₂,hb₂⟩⟩,piece⟩ := pieces a ha c hc hac clear
  change (l:ℝ) = a at rl
  change (u:ℝ) = c at ru
  subst a c
  refine ⟨l,u,(m₁,m₂),(b₁,b₂),by exact_mod_cast ha.1,by exact_mod_cast hac,
    by exact_mod_cast hc.2,inside,fun t ht => ?_⟩
  rw [piece t ht]
  exact Prod.ext (by simp [hm₁,hb₁]) (by simp [hm₂,hb₂])

namespace RationalExpr

/-- Extend two incident pieces by clamping their arguments at their shared knot.
The value at the knot is counted twice and must be subtracted once. -/
private def glue (k c : ℚ) (left right : RationalExpr Unit) : RationalExpr Unit :=
  .add (.add (subst (fun _ => .min (.var ()) (.const k)) left)
    (subst (fun _ => .max (.var ()) (.const k)) right)) (.const (-c))

private theorem eval_glue (k c : ℚ) (l r : RationalExpr Unit) (t : ℝ) :
    eval (fun _ => t) (glue k c l r) =
      eval (fun _ => Min.min t (k:ℝ)) l + eval (fun _ => Max.max t (k:ℝ)) r - c := by
  simp [glue,eval,sub_eq_add_neg]

end RationalExpr

/-- Both coordinates on the entire reading interval are rational expressions
in one variable. The formulas agree at knots and include both endpoints. -/
theorem RationalPolygon.exists_coordinate_expr {γ : ℝ → Plane} (h : RationalPolygon γ) :
    ∃ X Y : RationalExpr Unit, ∀ t ∈ Icc (0:ℝ) 7, γ t =
      (RationalExpr.eval (fun _ : Unit => t) X, RationalExpr.eval (fun _ : Unit => t) Y) := by
  classical
  obtain ⟨K,rat,pieces⟩ := h.closed_pieces
  have build (S : Finset ℝ) (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 7) (hb : b ∈ Icc (0:ℝ) 7)
      (hab : a < b) (interior : ∀ k ∈ K, k ∈ Ioo a b → k ∈ S) :
      ∃ X Y : RationalExpr Unit, ∀ t ∈ Icc a b, γ t =
        (RationalExpr.eval (fun _ : Unit => t) X, RationalExpr.eval (fun _ : Unit => t) Y) := by
    induction S using Finset.induction_on generalizing a b with
    | empty =>
      obtain ⟨m,c,⟨⟨m₁,hm₁⟩,⟨m₂,hm₂⟩⟩,⟨⟨c₁,hc₁⟩,⟨c₂,hc₂⟩⟩,piece⟩ :=
        pieces a ha b hb hab (fun k hk hin => Finset.notMem_empty k (interior k hk hin))
      refine ⟨.add (.scale m₁ (.var ())) (.const c₁),.add (.scale m₂ (.var ())) (.const c₂),fun t ht => ?_⟩
      rw [piece t ht]
      apply Prod.ext <;> simp [RationalExpr.eval,hm₁,hm₂,hc₁,hc₂,mul_comm]
    | @insert k S _ ih =>
      by_cases hk : k ∈ K ∧ k ∈ Ioo a b
      · have hk' : k ∈ Icc (0:ℝ) 7 := ⟨ha.1.trans hk.2.1.le,hk.2.2.le.trans hb.2⟩
        obtain ⟨X₁,Y₁,left⟩ := ih a k ha hk' hk.2.1 (fun j hj h =>
          (Finset.mem_insert.mp (interior j hj ⟨h.1,h.2.trans hk.2.2⟩)).resolve_left h.2.ne)
        obtain ⟨X₂,Y₂,right⟩ := ih k b hk' hb hk.2.2 (fun j hj h =>
          (Finset.mem_insert.mp (interior j hj ⟨hk.2.1.trans h.1,h.2⟩)).resolve_left h.1.ne')
        obtain ⟨q,hq⟩ := rat hk.1
        change (q:ℝ) = k at hq
        obtain ⟨⟨c₁,hc₁⟩,⟨c₂,hc₂⟩⟩ := h.rational_value q (hq ▸ hk')
        rw [hq] at hc₁ hc₂
        refine ⟨RationalExpr.glue q c₁ X₁ X₂,RationalExpr.glue q c₂ Y₁ Y₂,fun t ht => ?_⟩
        have hl := left (min t k) ⟨le_min ht.1 hk.2.1.le,min_le_right _ _⟩
        have hr := right (max t k) ⟨le_max_right _ _,max_le ht.2 hk.2.2.le⟩
        have join : γ t = γ (min t k) + γ (max t k) - γ k := by
          rcases le_total t k with e | e <;> simp [e]
        rw [join,hl,hr,RationalExpr.eval_glue,RationalExpr.eval_glue,hq,hc₁,hc₂]
        rfl
      · exact ih a b ha hb hab (fun j hj hin =>
          (Finset.mem_insert.mp (interior j hj hin)).resolve_left (by rintro rfl; exact hk ⟨hj,hin⟩))
  exact build K 0 7 (by norm_num) (by norm_num) (by norm_num) fun _ hk _ => hk

end WellNestedWordProblem.MCFG.FiniteRank
