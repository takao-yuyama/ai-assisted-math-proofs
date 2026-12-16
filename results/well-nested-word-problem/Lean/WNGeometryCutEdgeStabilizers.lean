import WNGeometryCutQuotientAction
import WNGeometryPeriodicPoles
import WNMedianPretreeRaySupremum

/-! Boundary dynamics for a point stabilizing an edge of a cut quotient. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup

section CutCoordinate

variable {X : Type} [TopologicalSpace X] [ConnectedSpace X]

omit [ConnectedSpace X] in
private theorem atMostOneCentre (x : Completion X) :
    {c : CutPoint X | x.val c = none}.Subsingleton := by
  intro c hc d hd
  by_contra ne
  have h := x.property ne
  change x.val c = none at hc
  change x.val d = none at hd
  rw [hc, hd] at h
  simp at h

private theorem between_distinct_directions {a x b : Completion X}
    (middle : x ∈ (pretree (X := X)).interval a b) (aX : ¬ (pretree (X := X)).finiteInterval.r a x)
    {r s : X} (ar : Supports a r) (bs : Supports b s) :
    ∃ (c : CutPoint X) (D : SingletonCut c.val), r ∈ D.left ∧ s ∉ D.left ∧
      ∀ y : Completion X, a ∈ (pretree (X := X)).interval y x → ∀ t : X, Supports y t → t ∈ D.left := by
  classical
  let diff := {c : CutPoint X | a.val c ≠ x.val c}
  have inf : diff.Infinite := by
    intro fin
    exact aX ((Point.finite_interval_iff (fun c : CutPoint X => boundaryPoint c.val)
      boundaryPoint_center a x).mpr fin)
  let except : Set (CutPoint X) := Subtype.val ⁻¹' ({r, s} : Set X) ∪ {c | x.val c = none}
  have finite : except.Finite :=
    ((((finite_singleton s).insert r).preimage Subtype.val_injective.injOn :
      (Subtype.val ⁻¹' ({r, s} : Set X) : Set (CutPoint X)).Finite)).union (atMostOneCentre x).finite
  obtain ⟨c, hc, outside⟩ := inf.exists_notMem_finite finite
  have ncR : r ≠ c.val := fun e => outside (Or.inl (Or.inl e.symm))
  have ncS : s ≠ c.val := fun e => outside (Or.inl (Or.inr e.symm))
  have nonempty : x.val c ≠ none := fun e => outside (Or.inr e)
  have ax : a.val c ≠ x.val c := hc
  have hv : x.val c = b.val c := ((middle c).2.resolve_left ax.symm).resolve_right nonempty
  let pr : Puncture c.val := ⟨r, ncR⟩
  let ps : Puncture c.val := ⟨s, ncS⟩
  have av : a.val c = some (directionOf pr) := by rw [support_agrees ar c ncR]; simp [pointValue, pr, ncR]
  have bv : b.val c = some (directionOf ps) := by rw [support_agrees bs c ncS]; simp [pointValue, ps, ncS]
  have neDir : directionOf pr ≠ directionOf ps := by
    intro eq
    exact ax (av.trans ((congrArg some eq).trans (hv.trans bv).symm))
  obtain ⟨D, rLeftOpen, sRightOpen⟩ := (direction_ne_iff_separates pr ps).mp neDir
  have rl : r ∈ D.left :=
    (show r ∈ D.left ∪ D.right from D.cover ▸ mem_univ _).resolve_right rLeftOpen
  refine ⟨c, D, rl, sRightOpen, fun y ordered t support => support c D ?_⟩
  have matchDirection : a.val c = y.val c :=
    (ordered c).2.resolve_right (fun h => h.elim ax (fun no => by rw [av] at no; cases no))
  exact Or.inr ⟨pr, matchDirection.symm.trans av, rl⟩

end CutCoordinate

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp
variable [conn : ConnectedSpace (Boundary (wordDistance m) (1 : G))]
variable [comp : CompactSpace (Boundary (wordDistance m) (1 : G))]

omit conn comp in
private theorem positive_pole_of_closed_trap {g : G} (gi : Function.Injective (fun z : ℤ => g^z))
    {r s : Y} (hp : Shadows m (repr r) (fun n => g^n)) (hn : Shadows m (repr s) (fun n => g⁻¹^n))
    {K : Set Y} (closed : IsClosed K) {x : Y} (xs : x ≠ s) (orb : ∀ n : ℕ, β (g^n) x ∈ K) :
    r ∈ K := by
  let _ : T2Space Y := hausdorff_boundary m C hyp
  by_contra outside
  obtain ⟨N, into⟩ := north_south m C hyp r s gi hp hn Kᶜ {x}ᶜ closed.isOpen_compl outside
    isClosed_singleton.isOpen_compl xs.symm
  exact into N le_rfl x (fun h => h rfl) (orb N)

include conn comp in
private theorem fixed_point_supports_a_pole {g : G} (gi : Function.Injective (fun z : ℤ => g^z))
    {r s : Y} (hp : Shadows m (repr r) (fun n => g^n)) (hn : Shadows m (repr s) (fun n => g⁻¹^n))
    {v : Completion Y} (fixed : pointImage (β g) v = v) : Supports v r ∨ Supports v s := by
  obtain ⟨x, support⟩ := exists_support v
  by_cases e : x = s
  · exact Or.inr (e ▸ support)
  apply Or.inl
  exact positive_pole_of_closed_trap m C hyp gi hp hn (isClosed_support v) e fun n => by
    have eq : pointImage (β (g^n)) v = v := by
      rw [map_pow]
      exact pointImage_pow_fixed fixed n
    change Supports v (β (g^n) x)
    simpa only [eq] using support_image (β (g^n)) support

variable {R : Setoid (Boundary (wordDistance m) (1 : G))} {above : finiteCutSetoid _ ≤ R}
variable (equiv : ∀ g x y, R.r x y → R.r (boundaryAction m C hyp g x) (boundaryAction m C hyp g y))
variable (full : (pretree (X := Boundary (wordDistance m) (1 : G))).Full (lifted R above))
local notation "M" => (pretree (X := Y))
local notation "L" => lifted R above
local notation "Q" => MedianPretree.quotient M L full
local notation "σ" => quotientMove (above := above) β equiv
local notation "π" => Quotient.mk L

private theorem one_pole_per_fixed_class {g : G} (gi : Function.Injective (fun z : ℤ => g^z))
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    {p q : Completion Y} (pFixed : pointImage (β g) p = p) (qFixed : pointImage (β g) q = q)
    (dist : π p ≠ π q) :
    ∃ (h : G) (r s : Y), (h = g ∨ h = g⁻¹) ∧ Function.Injective (fun z : ℤ => h^z) ∧
      Shadows m (repr r) (fun n => h^n) ∧ Shadows m (repr s) (fun n => h⁻¹^n) ∧ Supports p s ∧ Supports q r := by
  obtain ⟨r, s, _, hp, hn⟩ := exists_power_poles m C hyp wp g gi
  have disjoint {z : Y} (pz : Supports p z) (qz : Supports q z) : False := by
    apply dist
    have relate := finiteInterval_le_lifted R above
    exact Quotient.sound ((L).trans (relate (finite_interval_of_support pz))
      ((L).symm (relate (finite_interval_of_support qz))))
  rcases fixed_point_supports_a_pole m C hyp gi hp hn pFixed with pr | ps
  · have qs := (fixed_point_supports_a_pole m C hyp gi hp hn qFixed).resolve_left (disjoint pr)
    have inv : Function.Injective (fun z : ℤ => g⁻¹^z) := by
      intro i j e
      exact gi (by simpa using e)
    exact ⟨g⁻¹, s, r, Or.inr rfl, inv, hn, by simpa only [inv_inv] using hp, pr, qs⟩
  · have qr := (fixed_point_supports_a_pole m C hyp gi hp hn qFixed).resolve_right (disjoint ps)
    exact ⟨g, r, s, Or.inl rfl, gi, hp, hn, ps, qr⟩

include full in
private theorem fixed_of_move_through_class {g : G} {a b : Quotient L} {p : Completion Y}
    (gate : (M).Gate L a b p) (fa : σ g a = a) (fb : σ g b = b) :
    ∃ q x, pointImage (β g) q = q ∧ π x = b ∧ x ∈ (M).interval p q := by
  have fixed := quotientAction_gate_fixed β equiv g gate fa fb
  have step (y : Completion Y) (yb : π y = b) : π (pointImage (β g) y) = b := by
    rw [← quotientAction_mk β equiv, yb, fb]
  exact (M).fixed_point_reached_through_class Point.ray_suprema full (pointEquiv (β g))
    (fun {_ _ _} h => pointImage_between (β g) h)
    (fun {_ _ _} h => pointImage_between (β g).symm h) fixed step

/-- A nonidentity edge stabilizer in the torsion-free group forces a
terminal endpoint in the quotient graph. -/
theorem stabilized_edge_has_terminal_endpoint
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) {g : G} (gNon : g ≠ 1)
    {a b : Quotient L} (ab : (Q).graph.Adj a b) (fa : σ g a = a) (fb : σ g b = b) :
    (∀ c, (Q).graph.Adj a c → c = b) ∨ (∀ c, (Q).graph.Adj b c → c = a) := by
  have terminal {a b : Quotient L} (ab : (Q).graph.Adj a b) (fa : σ g a = a) (fb : σ g b = b)
      {p : Completion Y} (gate : (M).Gate L a b p) :
      ∀ c, (Q).graph.Adj a c → c = b := by
    have pFixed := quotientAction_gate_fixed β equiv g gate fa fb
    obtain ⟨q, x, fq, xb, towardQ⟩ := fixed_of_move_through_class m C hyp equiv full gate fa fb
    have pq : π p ≠ π q := by
      intro contrary
      have inside := full (Quotient.exact contrary) towardQ
      exact ab.1 (gate.1.symm.trans ((Quotient.sound inside).trans xb))
    have gi : Function.Injective (fun z : ℤ => g^z) :=
      injective_zpow_iff_not_isOfFinOrder.mpr (fun fin => gNon (tf g fin))
    obtain ⟨h, r, s, pick, hi, hp, hn, ps, qr⟩ :=
      one_pole_per_fixed_class m C hyp gi wp pFixed fq pq
    have aX : ¬ (M).finiteInterval.r p x := by
      intro fin
      have eq := Quotient.sound (finiteInterval_le_lifted R above fin)
      exact ab.1 (gate.1.symm.trans (eq.trans xb))
    obtain ⟨_, D, _, rs, side⟩ := between_distinct_directions towardQ aX ps qr
    have invFixed {u : Quotient L} (f : σ g u = u) : σ g⁻¹ u = u := by
      have e := congrArg (σ g⁻¹) f
      rw [← quotientMove_mul, inv_mul_cancel, quotientMove_one] at e
      exact e.symm
    have fixA : σ h a = a := pick.elim (fun e => e.symm ▸ fa) (fun e => e.symm ▸ invFixed fa)
    have fixB : σ h b = b := pick.elim (fun e => e.symm ▸ fb) (fun e => e.symm ▸ invFixed fb)
    have powers {u : Quotient L} (fixed : σ h u = u) (n : ℕ) : σ (h^n) u = u := by
      induction n with
      | zero => rw [pow_zero, quotientMove_one]
      | succ n ih => rw [pow_succ, quotientMove_mul, fixed, ih]
    intro c ac
    by_contra diff
    obtain ⟨y, yc⟩ := Quotient.exists_rep c
    obtain ⟨t, supp⟩ := exists_support y
    have orbit (n : ℕ) : β (h^n) t ∈ D.left := by
      have adj := quotientAction_adj β equiv full (h^n) ac
      rw [powers fixA n] at adj
      have other : b ≠ σ (h^n) c := by
        rw [← powers fixB n]
        exact (quotientMove_injective β equiv (h^n)).ne (Ne.symm diff)
      have reprEq : π (pointImage (β (h^n)) y) = σ (h^n) c := by
        rw [← quotientAction_mk β equiv, yc]
      have between := (M).gate_between_other_neighbors L full gate ab adj other xb reprEq
      exact side _ between _ (support_image (β (h^n)) supp)
    have ts : t = s := by
      by_contra ne
      exact rs (positive_pole_of_closed_trap m C hyp hi hp hn D.leftClosed ne orbit)
    have yp : (M).finiteInterval.r y (boundaryPoint s) := finite_interval_of_support (ts ▸ supp)
    have pp : (M).finiteInterval.r p (boundaryPoint s) := finite_interval_of_support ps
    have eq := Quotient.sound (finiteInterval_le_lifted R above
      ((M).finiteInterval.trans pp ((M).finiteInterval.symm yp)))
    exact ac.1 (gate.1.symm.trans (eq.trans yc))
  rcases (M).gate_of_adjacent_classes L full Point.complete_directions ab with ⟨p, gate⟩ | ⟨p, gate⟩
  · exact Or.inl (terminal ab fa fb gate)
  · exact Or.inr (terminal ab.symm fb fa gate)

#print axioms stabilized_edge_has_terminal_endpoint

end WellNestedWordProblem.Geometry.RayBoundary.CutTree
