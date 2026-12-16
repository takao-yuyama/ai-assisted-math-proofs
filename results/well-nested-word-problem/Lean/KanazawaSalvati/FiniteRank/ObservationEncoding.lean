import KanazawaSalvati.FiniteRank.RationalEvaluation
import KanazawaSalvati.FiniteRank.Observations

/-! A finite observation problem as rational arithmetic on its endpoint array.
Closed cells handle endpoints at polygon corners and zero-length spans. -/
namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set BigOperators
namespace ObservationEncoding

private abbrev E (ι : Type*) := RationalExpr ι
private abbrev Rows (ι : Type*) := List (E ι × E ι)

private def sumE {ι : Type*} : (n : ℕ) → (Fin n → E ι) → E ι
  | 0, _ => .const 0
  | n+1, f => .add (f 0) (sumE n (fun i => f i.succ))

private theorem eval_sum {ι : Type*} (x : ι → ℝ) (n : ℕ) (f : Fin n → E ι) :
    RationalExpr.eval x (sumE n f) = ∑ i, RationalExpr.eval x (f i) := by
  induction n with
  | zero => simp [sumE,RationalExpr.eval]
  | succ n ih => simp only [sumE,RationalExpr.eval,Fin.sum_univ_succ,ih]

private def diff {ι : Type*} (p q : E ι) : E ι := .add p (.scale (-1) q)
private def allRows {α ι : Type*} [Fintype α] [LinearOrder α] (f : α → Rows ι) : Rows ι := (Finset.univ.sort (fun a b : α => a ≤ b)).flatMap f
private def within {ι : Type*} (a b : E ι) (ε : ℚ) : Rows ι :=
  [(a,.add b (.const ε)), (b,.add a (.const ε))]

private theorem sat_all {α ι : Type*} [Fintype α] [LinearOrder α] (f : α → Rows ι) (x : ι → ℝ) :
    RationalExpr.Satisfied (allRows f) x ↔ ∀ i, RationalExpr.Satisfied (f i) x := by
  simp [RationalExpr.Satisfied,allRows,List.mem_flatMap]
  exact ⟨fun h i a b => h a b i,fun h a b i => h i a b⟩

private theorem sat_append {ι : Type*} (a b : Rows ι) (x : ι → ℝ) :
    RationalExpr.Satisfied (a++b) x ↔ RationalExpr.Satisfied a x ∧ RationalExpr.Satisfied b x := by
  simp [RationalExpr.Satisfied,List.mem_append,or_imp,forall_and]

private theorem sat_within {ι : Type*} (a b : E ι) (ε : ℚ) (x : ι → ℝ) :
    RationalExpr.Satisfied (within a b ε) x ↔
    |RationalExpr.eval x a - RationalExpr.eval x b| ≤ (ε:ℝ) := by
  simp [RationalExpr.Satisfied,within,RationalExpr.eval,abs_le]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

variable {τ : Type*} {r : ℕ}
private abbrev Vars (τ : Type*) (r : ℕ) := τ × Fin r × Bool
private def tip (t : τ) (i : Fin r) (b : Bool) : E (Vars τ r) := .var (t,i,b)
def spans (x : Vars τ r → ℝ) (t : τ) (i : Fin r) : Span := (x (t,i,false),x (t,i,true))

private def validRows (t : τ) : Rows (Vars τ r) := allRows (fun i : Fin r =>
  [(.const 0,tip t i false),(tip t i false,tip t i true),(tip t i true,.const 7)] ++
    allRows (fun j : Fin r => if i < j then [(tip t i true,tip t j false)] else []))

private theorem sat_valid (t : τ) (x : Vars τ r → ℝ) :
    RationalExpr.Satisfied (validRows t) x ↔ ∀ i, 0 ≤ (spans x t i).1 ∧
      (spans x t i).Valid ∧ (spans x t i).2 ≤ 7 ∧
      ∀ j, i < j → (spans x t i).2 ≤ (spans x t j).1 := by
  simp only [validRows,sat_all,sat_append]
  apply forall_congr'; intro i
  simp [RationalExpr.Satisfied,tip,RationalExpr.eval,spans,Span.Valid,
    List.mem_ite_nil_right,and_assoc]

private def massE (t : τ) : E (Vars τ r) := sumE r fun i => diff (tip t i true) (tip t i false)
private def commonE (t s : τ) : E (Vars τ r) :=
  sumE r fun i => sumE r fun j =>
    .max (.const 0) (diff (.min (tip t i true) (tip s j true)) (.max (tip t i false) (tip s j false)))

private theorem eval_mass (t : τ) (x : Vars τ r → ℝ) :
    RationalExpr.eval x (massE t) = mass (spans x t) := by
  simp [massE,eval_sum,mass,diff,tip,RationalExpr.eval,spans,Span.length,sub_eq_add_neg]

private theorem eval_common (t s : τ) (x : Vars τ r → ℝ) :
    RationalExpr.eval x (commonE t s) = mass (cross (spans x t) (spans x s)) := by
  have clip (a b : ℝ) : max 0 (b-a) = max a b-a := by
    rcases le_total a b with h | h <;> simp [h,sub_nonneg.mpr,sub_nonpos.mpr]
  simp [commonE,eval_sum,mass,Fintype.sum_prod_type,Span.length,Span.clip,cross,
    diff,tip,RationalExpr.eval,spans,← sub_eq_add_neg,clip]

private def displacementE (F : E Unit) (t : τ) : E (Vars τ r) := sumE r fun i =>
  diff (F.rename (fun _ => (t,i,true))) (F.rename (fun _ => (t,i,false)))

private theorem eval_displacement (F : E Unit) (t : τ) (x : Vars τ r → ℝ) :
    RationalExpr.eval x (displacementE F t) =
      displacement (fun u => RationalExpr.eval (fun _ : Unit => u) F) (spans x t) := by
  simp [displacementE,eval_sum,displacement,diff,RationalExpr.eval,spans,Function.comp_def,sub_eq_add_neg]

private instance [Fintype τ] [LinearOrder τ] (s t : τ) : Decidable (s ⋖ t) :=
  inferInstanceAs (Decidable (s < t ∧ ∀ u : τ, s < u → ¬ u < t))

/-- Enumerate the weak comparisons on a finite clock. Two inequalities encode
each absolute-error bound. Only consecutive observations require an intersection test. -/
def rows [Fintype τ] [LinearOrder τ] (r : ℕ) (clock : τ → ℚ) (X Y : RationalExpr Unit) (ε : ℚ) :
    List (RationalExpr (τ × Fin r × Bool) × RationalExpr (τ × Fin r × Bool)) :=
  allRows fun t : τ => validRows t ++ within (massE t) (.const (7-clock t)) ε ++
    within (displacementE X t) (.const 0) ε ++ within (displacementE Y t) (.const 0) ε ++
    allRows fun s : τ => if s ⋖ t then [(massE t,commonE t s)] else []

noncomputable def curveOf (X Y : RationalExpr Unit) (u : ℝ) : Plane :=
  (RationalExpr.eval (fun _ : Unit => u) X, RationalExpr.eval (fun _ : Unit => u) Y)

private theorem satisfies_le [Fintype τ] [LinearOrder τ] (clock : τ → ℚ) (X Y : E Unit) (ε : ℚ) (x : Vars τ r → ℝ) :
    RationalExpr.Satisfied (rows r clock X Y ε) x ↔ ∀ t, 
      (∀ i, 0 ≤ (spans x t i).1 ∧ (spans x t i).Valid ∧ (spans x t i).2 ≤ 7 ∧
        ∀ j, i < j → (spans x t i).2 ≤ (spans x t j).1) ∧
      |mass (spans x t)-(7-(clock t:ℝ))| ≤ ε ∧
      ‖displacement (curveOf X Y) (spans x t)‖ ≤ ε ∧
      ∀ s, s ⋖ t → mass (spans x t) ≤ mass (cross (spans x t) (spans x s)) := by
  simp only [rows,sat_all,sat_append,sat_valid,sat_within,eval_mass,eval_displacement]
  apply forall_congr'; intro t
  have nesting (s : τ) :
      RationalExpr.Satisfied (if s ⋖ t then [(massE t,commonE t s)] else []) x ↔
      (s ⋖ t → mass (spans x t) ≤ mass (cross (spans x t) (spans x s))) := by
    by_cases h : s ⋖ t
    · simp [h,RationalExpr.Satisfied,eval_common,eval_mass]
    · simp [h,RationalExpr.Satisfied]
  simp only [nesting,RationalExpr.eval,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_zero,sub_zero,and_assoc]
  simp [curveOf,displacement,Prod.norm_def,Prod.fst_sum,Prod.snd_sum,Real.norm_eq_abs,and_assoc]

theorem satisfies [Fintype τ] [LinearOrder τ] (clock : τ → ℚ) (X Y : E Unit) (ε : ℚ) (x : Vars τ r → ℝ) :
    RationalExpr.Satisfied (rows r clock X Y ε) x ↔ ∀ t, 
      (∀ i, 0 ≤ (spans x t i).1 ∧ (spans x t i).Valid ∧ (spans x t i).2 ≤ 7 ∧
        ∀ j, i < j → (spans x t i).2 ≤ (spans x t j).1) ∧
      |mass (spans x t)-(7-(clock t:ℝ))| ≤ ε ∧
      ‖displacement (curveOf X Y) (spans x t)‖ ≤ ε ∧
      ∀ s, s ⋖ t → mass (cross (spans x t) (spans x s)) = mass (spans x t) := by
  rw [satisfies_le]
  constructor
  · intro ok t
    let P (u : τ) := Layout.ofSpans (spans x u) (fun i => ((ok u).1 i).1)
      (fun i => ((ok u).1 i).2.2.1) (fun i => ((ok u).1 i).2.1)
      (fun i j h => ((ok u).1 i).2.2.2 j h)
    refine ⟨(ok t).1,(ok t).2.1,(ok t).2.2.1,fun s hs => le_antisymm ?_ ((ok t).2.2.2 s hs)⟩
    exact mass_mono (fun _ => Span.valid_clip _ _) (P t).valid_span
      (disjoint_cross (P t).disjoint (P s).disjoint) (P t).disjoint (by
        rw [cover_cross]; exact inter_subset_left)
  · intro ok t
    exact ⟨(ok t).1,(ok t).2.1,(ok t).2.2.1,fun s hs => ((ok t).2.2.2 s hs).ge⟩

/-- The endpoint assignment of a family of actual layouts. -/
def coordinates (P : τ → Layout 7 r) (k : τ × Fin r × Bool) : ℝ :=
  if k.2.2 then ((P k.1).spans k.2.1).2 else ((P k.1).spans k.2.1).1

@[simp] theorem spans_coordinates (P : τ → Layout 7 r) (t : τ) :
    spans (coordinates P) t = (P t).spans := by ext i <;> simp [spans,coordinates]

theorem coordinates_injective : Function.Injective (coordinates (τ := τ) (r := r)) := by
  intro P Q eq
  funext t
  apply Subtype.ext
  funext i
  apply Prod.ext <;> apply Subtype.ext
  · exact congrFun eq (t,i,false)
  · exact congrFun eq (t,i,true)

/-- Exact correspondence between the enumerated inequalities and nested
endpoint layouts, including the error allowance and degenerate intervals. -/
theorem exists_layout_iff {T : ℝ} {D : Finset (Icc (0:ℝ) T)} (clock : D → ℚ)
    (times : ∀ t : D, (clock t:ℝ) = t.val.val) (X Y : RationalExpr Unit) (ε : ℚ)
    (x : (D × Fin r × Bool) → ℝ) : RationalExpr.Satisfied (rows r clock X Y ε) x ↔
    ∃ S : D → Layout 7 r, coordinates S = x ∧ ObservesWithin (curveOf X Y) (ε:ℝ) S := by
  constructor
  · intro ok
    have eqs := (satisfies clock X Y ε x).1 ok
    let P (t : D) := Layout.ofSpans (spans x t) (fun i => ((eqs t).1 i).1)
      (fun i => ((eqs t).1 i).2.2.1) (fun i => ((eqs t).1 i).2.1)
      (fun i j h => ((eqs t).1 i).2.2.2 j h)
    let : LocallyFiniteOrder D := Fintype.toLocallyFiniteOrder
    have nested : Antitone (fun t : D => cover (P t).spans) := by
      apply (antitone_iff_forall_covBy _).2
      intro s t hst
      exact (mass_cross_eq_iff (P t).valid_span (P t).disjoint (P s).disjoint).mp
        ((eqs t).2.2.2 s hst)
    refine ⟨P,?_,fun t => ?_,fun t => (eqs t).2.2.1,fun _ _ h => nested h⟩
    · funext ⟨t,i,b⟩; cases b <;> rfl
    · rw [←times t]; exact (eqs t).2.1
  · rintro ⟨P,rfl,hm,hb,hs⟩
    refine (satisfies clock X Y ε _).2 (fun t => ?_)
    rw [spans_coordinates,times]
    refine ⟨fun i => ⟨(P t).lower i,(P t).valid_span i,(P t).upper i,fun _ hj => (P t).order hj⟩,
      hm t,hb t,fun s hst => ?_⟩
    rw [spans_coordinates]
    apply (mass_cross_eq_iff (P t).valid_span (P t).disjoint (P s).disjoint).mpr
    exact hs s t hst.le

theorem satisfied_layout_iff {T : ℝ} {D : Finset (Icc (0:ℝ) T)} (clock : D → ℚ)
    (times : ∀ t : D, (clock t:ℝ) = t.val.val) (X Y : RationalExpr Unit) (ε : ℚ)
    (P : D → Layout 7 r) : RationalExpr.Satisfied (rows r clock X Y ε) (coordinates P) ↔
    ObservesWithin (curveOf X Y) (ε:ℝ) P := by
  rw [exists_layout_iff clock times]
  constructor
  · rintro ⟨Q,h,hQ⟩
    exact coordinates_injective h ▸ hQ
  · exact fun hP => ⟨P,rfl,hP⟩

theorem real_rows_iff {T : ℝ} {D : Finset (Icc (0:ℝ) T)} (clock : D → ℚ)
    (times : ∀ t : D, (clock t:ℝ) = t.val.val) (X Y : RationalExpr Unit) (ε : ℚ) :
    (∃ x, RationalExpr.Satisfied (rows r clock X Y ε) (x : (D × Fin r × Bool) → ℝ)) ↔
    ∃ P : D → Layout 7 r, ObservesWithin (curveOf X Y) (ε:ℝ) P := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨P,_,hP⟩ := (exists_layout_iff clock times X Y ε x).1 hx
    exact ⟨P,hP⟩
  · rintro ⟨P,hP⟩
    exact ⟨_,(satisfied_layout_iff clock times X Y ε P).2 hP⟩

private theorem displacement_congr_curve {γ ψ : PlanePath} (eqn : EqOn γ ψ (Icc 0 7))
    (P : Layout 7 r) : displacement γ P.spans = displacement ψ P.spans := by
  apply Finset.sum_congr rfl
  intro i _
  rw [eqn ⟨(P.lower i).trans (P.valid_span i),P.upper i⟩,
      eqn ⟨P.lower i,(P.valid_span i).trans (P.upper i)⟩]

theorem observes_congr {T : ℝ} {D : Finset (Icc (0:ℝ) T)} {γ ψ : PlanePath}
    (eqn : EqOn γ ψ (Icc 0 7)) (ε : ℝ) (P : D → Layout 7 r) :
    ObservesWithin γ ε P ↔ ObservesWithin ψ ε P := by
  simp only [ObservesWithin,displacement_congr_curve eqn]

/-- One pair of rational coordinate expressions works for every rational
tolerance and every rank. All models may be searched for over the rationals. -/
theorem rational_observations_iff {γ : PlanePath} (poly : RationalPolygon γ)
    {T : ℝ} {D : Finset (Icc (0:ℝ) T)} (clock : D → ℚ)
    (times : ∀ t : D, (clock t:ℝ) = t.val.val) :
    ∃ X Y : RationalExpr Unit, EqOn γ (curveOf X Y) (Icc 0 7) ∧ ∀ (r : ℕ) (ε : ℚ),
      (∃ P : D → Layout 7 r, ObservesWithin γ (ε:ℝ) P) ↔
      ∃ y : (D × Fin r × Bool) → ℚ, RationalExpr.Satisfied (rows r clock X Y ε) y := by
  obtain ⟨X,Y,coord⟩ := poly.exists_coordinate_expr
  have eqn : EqOn γ (curveOf X Y) (Icc 0 7) := fun _ hu => coord _ hu
  refine ⟨X,Y,eqn,fun r ε => ?_⟩
  exact (exists_congr fun P => observes_congr eqn _ P).trans
    ((real_rows_iff clock times X Y ε).symm.trans (RationalExpr.real_feasible_iff_rational _))

end ObservationEncoding
end WellNestedWordProblem.MCFG.FiniteRank
