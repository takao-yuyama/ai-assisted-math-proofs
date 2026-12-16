import WNPlaneSignedBigPowers
import WNSimultaneousOrder

/-! For large powers in two different directions the order of their
product exceeds any fixed finite bound. A uniform exponent for finite
order elements turns this into the DifferentPowers hypothesis. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open WellNestedWordProblem.PowerRays (separated product)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

def alternating (a b : G) : ℕ→List G
  | 0 => []
  | r+1 => a::b::alternating a b r

private theorem alt_sep {a b : G} (diff : ¬Related a b) (r : ℕ) : separated (alternating a b r) := by
  induction r with
  | zero => trivial
  | succ r ih =>
    refine ⟨diff,?_⟩
    cases r with
    | zero => trivial
    | succ r => exact ⟨fun h => diff (MullerSchupp.ParentCosets.related_symm h),ih⟩

omit [Group G] in
private theorem alt_mem {a b x : G} {r : ℕ} (h : x∈alternating a b r) : x=a ∨ x=b := by
  induction r with
  | zero => contradiction
  | succ r ih =>
    rcases List.mem_cons.mp h with e|h
    · exact Or.inl e
    · rcases List.mem_cons.mp h with e|h
      · exact Or.inr e
      · exact ih h

private theorem alt_product (a b : G) (f : G→ℕ) (r : ℕ) :
    ((alternating a b r).map (fun x => x ^ f x)).prod=(a^(f a)*b^(f b))^r := by
  induction r with
  | zero => simp [alternating]
  | succ r ih => simp [alternating,ih,pow_succ',mul_assoc]

private theorem project_inf {a : G} (inf : ¬IsOfFinOrder a) : InfiniteOrder a := by
  intro n hn eq; apply inf
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,(natPow_project a n).symm.trans eq⟩

theorem large_two_power {ev : T→G} (tf : TorsionFiniteWP) (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (a b : G) (ia : ¬IsOfFinOrder a)
    (ib : ¬IsOfFinOrder b) (diff : ¬Related a b) (r : ℕ) (pos : 0<r) :
    ∃D:ℕ,∀l n:ℕ,D≤l→D≤n→(a^l*b^n)^r≠1 := by
  classical
  let w := alternating a b r
  let lab (i : Fin w.length) := w[i.val]
  have wl : 0<w.length := by cases r with | zero => omega | succ r => simp [w,alternating]
  have full : (List.finRange w.length).map lab=w := by rw [←List.ofFn_eq_map]; exact List.ofFn_getElem
  have live (i : Fin w.length) : InfiniteOrder (lab i) := by
    rcases alt_mem (a:=a) (b:=b) (r:=r) (List.getElem_mem i.isLt) with h|h
    · change InfiniteOrder w[i.val]; rw [h]; exact project_inf ia
    · change InfiniteOrder w[i.val]; rw [h]; exact project_inf ib
  obtain ⟨B,good⟩ := big_powers_of_torsion tf m wp lab wl (by rw [full]; exact alt_sep diff _) live
  refine ⟨B+1,fun l n hl hn => ?_⟩
  let f (x : G) := if x=a then l else n
  have all (i : Fin w.length) : B<f (lab i) := by unfold f; split <;> omega
  have h := good (fun i => f (lab i)) all
  have convert (is : List (Fin w.length)) : product lab (fun i => f (lab i)) is=((is.map lab).map (fun x => x^f x)).prod := by
    induction is with
    | nil => rfl
    | cons i is ih => change MullerSchupp.ParentCosets.pow _ _*product _ _ _ = _; rw [natPow_project,ih]; rfl
  rw [convert,full] at h
  have ne : b≠a := fun eq => diff (eq ▸ MullerSchupp.ParentCosets.related_refl _)
  change ((alternating a b r).map (fun x => x^f x)).prod≠1 at h
  rw [alt_product] at h
  simpa [f,ne] using h

theorem escape_finite_orders {ev : T→G} (tf : TorsionFiniteWP) (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (a b : G) (ia : ¬IsOfFinOrder a)
    (ib : ¬IsOfFinOrder b) (diff : ¬Related a b) (bound : ℕ) :
    ∃ D : ℕ, ∀ l n : ℕ, D ≤ l → D ≤ n → ∀ r : ℕ, 0 < r → r ≤ bound → (a^l*b^n)^r ≠ 1 := by
  obtain ⟨D,h⟩ := large_two_power tf m wp a b ia ib diff bound.factorial (Nat.factorial_pos _)
  refine ⟨D,fun l n hl hn r pos small eq => h l n hl hn ?_⟩
  obtain ⟨q,hq⟩ := Nat.dvd_factorial pos small
  rw [hq,pow_mul,eq,one_pow]

theorem different_powers_of_bounded_torsion {ev : T→G} (tf : TorsionFiniteWP) (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (bounded : ∃r:ℕ,0<r ∧ ∀x:G,IsOfFinOrder x→x^r=1) : WellNestedWordProblem.SimultaneousOrder.DifferentPowers G := by
  obtain ⟨r,pos,bound⟩ := bounded
  intro a b ia ib diff
  obtain ⟨D,h⟩ := large_two_power tf m wp a b ia ib diff r pos
  exact ⟨D,fun l n hl hn finite => h l n hl hn (bound _ finite)⟩

#print axioms different_powers_of_bounded_torsion
end WNPlane.ShortCoset
