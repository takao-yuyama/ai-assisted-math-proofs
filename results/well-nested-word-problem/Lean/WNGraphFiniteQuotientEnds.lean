import WNGraphThreeCuts
import WNGraphControlledCuts

/-! For a graph with two ends, every finite cut distinguishes the same
two ends, up to switching sides. In a finite cyclic quotient, the ends
remain distinct exactly when the generator preserves a cut modulo a
finite change. -/
namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {X Y : Type} {D : SimpleGraph X} {E : SimpleGraph Y}

def FiniteDifference (A B : Set X) : Prop :=
  {x | ¬ (x ∈ A ↔ x ∈ B)}.Finite

namespace FiniteDifference

variable {A B C : Set X}

protected theorem refl (A : Set X) : FiniteDifference A A := by
  simp [FiniteDifference]

protected theorem symm (diff : FiniteDifference A B) : FiniteDifference B A :=
  diff.subset (fun _ bad same => bad same.symm)

protected theorem trans (first : FiniteDifference A B) (second : FiniteDifference B C) :
    FiniteDifference A C := by
  classical
  refine (first.union second).subset (fun x bad => ?_)
  by_contra miss
  have ab : x ∈ A ↔ x ∈ B := not_not.mp (fun h => miss (Or.inl h))
  have bc : x ∈ B ↔ x ∈ C := not_not.mp (fun h => miss (Or.inr h))
  exact bad (ab.trans bc)

protected theorem compl (diff : FiniteDifference A B) : FiniteDifference Aᶜ Bᶜ :=
  diff.subset (fun _ bad same => bad (not_congr same))

protected theorem preimage {f : Y → X} (diff : FiniteDifference A B) (inj : Function.Injective f) :
    FiniteDifference (f ⁻¹' A) (f ⁻¹' B) :=
  Set.Finite.preimage (f := f) inj.injOn diff

theorem finite_of_complement (diff : FiniteDifference A Aᶜ) : A.Finite :=
  diff.subset (fun _ hx h => h.mp hx hx)

end FiniteDifference

private theorem finite_frontier_compl {S : Set X} (small : (frontier D S).Finite) :
    (frontier D Sᶜ).Finite :=
  small.subset (fun _ ⟨y,e,cross⟩ => ⟨y,e,fun same => cross (not_congr same)⟩)

private theorem finite_frontier_inter {A B : Set X}
    (smallA : (frontier D A).Finite) (smallB : (frontier D B).Finite) :
    (frontier D (A ∩ B)).Finite := by
  classical
  apply (smallA.union smallB).subset
  rintro x ⟨y,adj,cross⟩
  by_contra miss
  exact cross (and_congr (not_not.mp (fun h => miss (Or.inl ⟨y,adj,h⟩)))
    (not_not.mp (fun h => miss (Or.inr ⟨y,adj,h⟩))))

theorem FiniteCut.congr_finiteDifference [D.LocallyFinite] {A B : Set X} (cut : FiniteCut D A)
    (diff : FiniteDifference A B) : FiniteCut D B := by
  classical
  let F : Set X := {x | ¬ (x ∈ A ↔ x ∈ B)}
  have small : F.Finite := diff
  have same (x : X) (out : x ∉ F) : x ∈ A ↔ x ∈ B := not_not.mp out
  refine ⟨(cut.leftInfinite.sdiff small).mono (fun x h => (same x h.2).mp h.1),
    (cut.rightInfinite.sdiff small).mono (fun x h => mt (same x h.2).mpr h.1),?_⟩
  apply ((cut.finiteFrontier.union small).union (small.biUnion (fun x _ => Set.toFinite (D.neighborSet x)))).subset
  rintro x ⟨y,adj,cross⟩
  by_cases hx : x ∈ F
  · exact Or.inl (Or.inr hx)
  by_cases hy : y ∈ F
  · exact Or.inr (mem_iUnion₂.mpr ⟨y,hy,adj.symm⟩)
  exact Or.inl (Or.inl ⟨y,adj,fun eq => cross ((same x hx).symm.trans (eq.trans (same y hy)))⟩)

private theorem no_three_infinite_parts [D.LocallyFinite] (connected : D.Preconnected)
    (noThree : ¬ ∃ e : Fin 3 → D.end, Function.Injective e)
    {A B C : Set X} (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (infA : A.Infinite) (infB : B.Infinite) (infC : C.Infinite)
    (smallA : (frontier D A).Finite) (smallB : (frontier D B).Finite) (smallC : (frontier D C).Finite) :
    False := by
  apply noThree
  refine exists_three_ends_of_disjoint_finiteCuts connected ![A,B,C] ?_ ?_
  · intro i j ne
    fin_cases i <;> fin_cases j
    all_goals first | exact (ne rfl).elim | exact ab | exact ab.symm | exact ac | exact ac.symm | exact bc | exact bc.symm
  · intro i
    fin_cases i
    · exact ⟨infA,infB.mono (fun _ h ha => Set.disjoint_left.mp ab ha h),smallA⟩
    · exact ⟨infB,infC.mono (fun _ h hb => Set.disjoint_left.mp bc hb h),smallB⟩
    · exact ⟨infC,infA.mono (fun _ h hc => Set.disjoint_left.mp ac h hc),smallC⟩

/-- Two finite cuts in a two-ended graph agree up to a finite change
and a possible exchange of the two sides. -/
theorem FiniteCut.same_or_complement [D.LocallyFinite] (connected : D.Preconnected)
    (noThree : ¬ ∃ e : Fin 3 → D.end, Function.Injective e) {A B : Set X}
    (cutA : FiniteCut D A) (cutB : FiniteCut D B) :
    FiniteDifference A B ∨ FiniteDifference A Bᶜ := by
  classical
  have finite_corner {U V : Set X} (cutU : FiniteCut D U) (cutV : FiniteCut D V)
      (one : (U ∩ V).Infinite) : (Uᶜ ∩ V).Finite := by
    have smallU := finite_frontier_compl cutU.finiteFrontier
    have smallV := finite_frontier_compl cutV.finiteFrontier
    have smallUV := finite_frontier_inter cutU.finiteFrontier cutV.finiteFrontier
    have smallOther := finite_frontier_inter smallU cutV.finiteFrontier
    by_contra two
    have exclude {W : Set X} (sub : W ⊆ Vᶜ) (smallW : (frontier D W).Finite) : W.Finite := by
      by_contra three
      exact no_three_infinite_parts connected noThree
        (Set.disjoint_left.mpr (fun _ h k => k.1 h.1))
        (Set.disjoint_left.mpr (fun _ h k => sub k h.2))
        (Set.disjoint_left.mpr (fun _ h k => sub k h.2))
        one two three smallUV smallOther smallW
    have both : ((U ∩ Vᶜ) ∪ (Uᶜ ∩ Vᶜ)).Finite :=
      (exclude inter_subset_right (finite_frontier_inter cutU.finiteFrontier smallV)).union
        (exclude inter_subset_right (finite_frontier_inter smallU smallV))
    exact cutV.rightInfinite (both.subset (fun x hx =>
      if h : x ∈ U then Or.inl ⟨h,hx⟩ else Or.inr ⟨h,hx⟩))
  have compare {V : Set X} (cutV : FiniteCut D V) (one : (A ∩ V).Infinite) : FiniteDifference A V := by
    have first := finite_corner cutA cutV one
    have second := finite_corner cutV cutA (inter_comm A V ▸ one)
    apply (first.union second).subset
    intro x bad
    by_cases hx : x ∈ A
    · exact Or.inr ⟨fun hy => bad (iff_of_true hx hy),hx⟩
    · exact Or.inl ⟨hx,by_contra (fun hy => bad (iff_of_false hx hy))⟩
  by_cases one : (A ∩ B).Infinite
  · exact Or.inl (compare cutB one)
  · right
    have other : (A ∩ Bᶜ).Infinite :=
      (cutA.leftInfinite.sdiff (not_not.mp one)).mono (fun _ h => ⟨h.1,fun hb => h.2 ⟨h.1,hb⟩⟩)
    exact compare ⟨cutB.rightInfinite,by simpa using cutB.leftInfinite,finite_frontier_compl cutB.finiteFrontier⟩ other

theorem FiniteCut.pullback_of_finite_fibers {B : Set Y}
    (cut : FiniteCut E B) (π : X → Y) (onto : Function.Surjective π)
    (proper : ∀ S : Set Y, S.Finite → (π ⁻¹' S).Finite)
    (mapEdge : ∀ {x y : X}, D.Adj x y → π x = π y ∨ E.Adj (π x) (π y)) :
    FiniteCut D (π ⁻¹' B) := by
  refine ⟨?_,?_,(proper _ cut.finiteFrontier).subset ?_⟩
  · intro finite
    exact cut.leftInfinite (finite.of_surjOn π (fun y hy => by
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,hy,rfl⟩))
  · intro finite
    exact cut.rightInfinite (finite.of_surjOn π (fun y hy => by
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,hy,rfl⟩))
  · rintro x ⟨y,e,cross⟩
    rcases mapEdge e with same | adj
    · apply (cross ?_).elim
      change π x ∈ B ↔ π y ∈ B
      rw [same]
    · exact ⟨π y,adj,cross⟩

private theorem FiniteCut.of_pullback {B : Set Y} (π : X → Y)
    (cut : FiniteCut D (π ⁻¹' B)) (onto : Function.Surjective π)
    (proper : ∀ S : Set Y, S.Finite → (π ⁻¹' S).Finite)
    (liftEdge : ∀ {x : X} {z : Y}, E.Adj (π x) z → ∃ y : X, D.Adj x y ∧ π y = z) :
    FiniteCut E B := by
  refine ⟨fun small => cut.leftInfinite (proper _ small), fun small => cut.rightInfinite (proper _ small),
    (cut.finiteFrontier.image π).subset ?_⟩
  rintro z ⟨w,e,cross⟩
  obtain ⟨x,hx⟩ := onto z
  obtain ⟨y,adj,hy⟩ := liftEdge (hx.symm ▸ e)
  refine ⟨x,⟨y,adj,?_⟩,hx⟩
  change ¬ (π x ∈ B ↔ π y ∈ B)
  rwa [hx,hy]

/-- A finite cut that is the pullback of a shore descends along a
surjective, finite-fibre graph map with the edge lifting property. -/
theorem FiniteCut.descend_of_finite_fibers {B : Set Y} (π : X → Y)
    (cut : FiniteCut D (π ⁻¹' B)) (onto : Function.Surjective π)
    (proper : ∀ S : Set Y, S.Finite → (π ⁻¹' S).Finite)
    (liftEdge : ∀ {x : X} {z : Y}, E.Adj (π x) z → ∃ y : X, D.Adj x y ∧ π y = z) :
    FiniteCut E B :=
  FiniteCut.of_pullback π cut onto proper liftEdge

private theorem preimage_pow_succ (e : Equiv.Perm X) (k : ℕ) (A : Set X) :
    (e^(k+1) : Equiv.Perm X) ⁻¹' A = e ⁻¹' ((e^k : Equiv.Perm X) ⁻¹' A) := by
  rw [pow_succ]
  rfl

/-- A finite cyclic graph quotient has two ends exactly when its
generator preserves the two ends of the cover. The right side expresses
the preservation by any finite cut, up to a finite change. -/
theorem nontrivial_end_iff_deck_preserves_cut [D.LocallyFinite] [E.LocallyFinite]
    (connectedD : D.Preconnected) (connectedE : E.Preconnected)
    (noThree : ¬ ∃ e : Fin 3 → D.end, Function.Injective e) {A : Set X} (cut : FiniteCut D A)
    (π : X → Y) (e : Equiv.Perm X) (n : ℕ) (onto : Function.Surjective π)
    (proper : ∀ S : Set Y, S.Finite → (π ⁻¹' S).Finite)
    (mapEdge : ∀ {x y : X}, D.Adj x y → π x = π y ∨ E.Adj (π x) (π y))
    (liftEdge : ∀ {x : X} {z : Y}, E.Adj (π x) z → ∃ y : X, D.Adj x y ∧ π y = z)
    (invariant : ∀ x, π (e x) = π x)
    (orbit : ∀ {x y : X}, π x = π y → ∃ k < n, (e^k : Equiv.Perm X) x = y) :
    Nontrivial E.end ↔ FiniteDifference A (e ⁻¹' A) := by
  classical
  constructor
  · intro ends
    obtain ⟨B,hB⟩ := finite_cut_of_nontrivial_end ends
    let U := π ⁻¹' B
    have hU : FiniteCut D U := hB.pullback_of_finite_fibers π onto proper mapEdge
    have eqU : e ⁻¹' U = U := by
      ext x
      change π (e x) ∈ B ↔ π x ∈ B
      rw [invariant]
    have compare {V : Set X} (h : FiniteDifference A V) (fixed : e ⁻¹' V = V) :
        FiniteDifference A (e ⁻¹' A) := by
      have translated : FiniteDifference (e ⁻¹' V) (e ⁻¹' A) := h.symm.preimage e.injective
      rw [fixed] at translated
      exact h.trans translated
    rcases cut.same_or_complement connectedD noThree hU with first | second
    · exact compare first eqU
    · exact compare second (by rw [preimage_compl,eqU])
  · intro fixed
    have powers (k : ℕ) : FiniteDifference A ((e^k : Equiv.Perm X) ⁻¹' A) := by
      induction k with
      | zero => simpa using FiniteDifference.refl A
      | succ k ih =>
        rw [preimage_pow_succ]
        exact fixed.trans (ih.preimage e.injective)
    have sat : FiniteDifference A (π ⁻¹' (π '' A)) := by
      apply (Set.finite_iUnion (fun k : Fin n => powers k)).subset
      intro x different
      have away : x ∉ A := by
        intro hx
        exact different (iff_of_true hx ⟨x,hx,rfl⟩)
      have hit : π x ∈ π '' A := by
        by_contra miss
        exact different (iff_of_false away miss)
      obtain ⟨y,hy,eq⟩ := hit
      obtain ⟨k,lt,hk⟩ := orbit eq.symm
      have mem : (e^k : Equiv.Perm X) x ∈ A := hk.symm ▸ hy
      exact mem_iUnion.mpr ⟨⟨k,lt⟩,fun same => away (same.mpr mem)⟩
    exact nontrivial_end_of_finite_cut connectedE
      (FiniteCut.of_pullback π (cut.congr_finiteDifference sat) onto proper liftEdge)

/-- If the generator reverses the two ends as measured by a finite cut,
its powers preserve them precisely at the even exponents. -/
theorem finiteDifference_preimage_pow_iff_even {A : Set X} (infinite : A.Infinite)
    (e : Equiv.Perm X) (swap : FiniteDifference (e ⁻¹' A) Aᶜ) (k : ℕ) :
    FiniteDifference A ((e^k : Equiv.Perm X) ⁻¹' A) ↔ Even k := by
  classical
  have powers (j : ℕ) : FiniteDifference ((e^j : Equiv.Perm X) ⁻¹' A) (if Even j then A else Aᶜ) := by
    induction j with
    | zero => simpa using FiniteDifference.refl A
    | succ j ih =>
      rw [preimage_pow_succ]
      by_cases h : Even j
      · rw [ite_eq_left h] at ih
        rw [ite_eq_right (show ¬ Even (j+1) from fun hj => Nat.even_add_one.mp hj h)]
        exact (ih.preimage e.injective).trans swap
      · rw [ite_eq_right h] at ih
        rw [ite_eq_left (Nat.even_add_one.mpr h)]
        exact (ih.preimage e.injective).trans (by simpa only [preimage_compl,compl_compl] using swap.compl)
  constructor
  · intro fd
    by_contra odd
    have other := powers k
    rw [ite_eq_right odd] at other
    exact infinite ((fd.trans other).finite_of_complement)
  · intro even
    have agrees := powers k
    rw [ite_eq_left even] at agrees
    exact agrees.symm

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.same_or_complement
#print axioms WellNestedWordProblem.GraphEnds.nontrivial_end_iff_deck_preserves_cut
#print axioms WellNestedWordProblem.GraphEnds.finiteDifference_preimage_pow_iff_even
