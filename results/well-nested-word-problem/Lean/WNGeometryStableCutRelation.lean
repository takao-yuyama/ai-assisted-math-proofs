import WNGeometryFiniteCutSuccessor
import WNGeometryRationalCutQuotient
import WNGeometryFixedCutSuccessor

/-! Once a convex cut relation stops changing under finite-interval
coarsening, distinct classes are separated by rational chains. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X : Type} [TopologicalSpace X] [ConnectedSpace X]

private theorem separator_on_connected {x y z : X} {K : Set X} (conn : IsPreconnected K)
    (xk : x ∈ K) (yk : y ∈ K) (sep : z ∈ singletonSeparators x y) : z ∈ K := by
  obtain ⟨A, l, r⟩ := sep
  by_contra missing
  have left : x ∈ A.left := (show x ∈ A.left ∪ A.right from A.cover ▸ mem_univ _).resolve_right l
  exact r (A.side_subset_of_avoiding K conn missing ⟨x, xk, left⟩ yk)

theorem stable_cut_relation_eq_rational (R : Setoid X) (convex : CutConvex R)
    (below : R ≤ rationalCutSetoid X) (stable : finiteCutSuccessor R = R) :
    R = rationalCutSetoid X := by
  classical
  apply le_antisymm below
  intro x y rational
  by_contra hxy
  have pick (u v : X) (ne : ¬ R.r u v) :
      ∃ q ∈ singletonSeparators u v, ¬ R.r u q ∧ ¬ R.r v q := by
    have inf : (Quotient.mk R '' singletonSeparators u v).Infinite := fun fin =>
      ne (stable ▸ (show (finiteCutSuccessor R).r u v from fin))
    obtain ⟨_, ⟨q, mid, rfl⟩, apart⟩ := inf.exists_notMem_finite
      ((finite_singleton (Quotient.mk R v)).insert (Quotient.mk R u))
    exact ⟨q, mid, fun h => apart (Or.inl (Quotient.sound (R.symm h))),
      fun h => apart (Or.inr (Quotient.sound (R.symm h)))⟩
  let Raw := singletonSeparators x y
  have assign (p : Raw) : ∃ A : SingletonCut p.val, x ∈ A.rightᶜ ∧ y ∈ A.leftᶜ := p.property
  choose A side using assign
  let U (p : Raw) := (A p).rightᶜ
  have chosen (p : Raw) : (p : X) ∈ (A p).left ∩ (A p).right := (A p).seam ▸ mem_singleton _
  have xl (p : Raw) : x ∈ (A p).left :=
    (show x ∈ (A p).left ∪ (A p).right from (A p).cover ▸ mem_univ _).resolve_right (side p).1
  have yr (p : Raw) : y ∈ (A p).right :=
    (show y ∈ (A p).left ∪ (A p).right from (A p).cover ▸ mem_univ _).resolve_left (side p).2
  have before {p q : Raw} (lt : U p ⊂ U q) : (p : X) ∈ (A q).rightᶜ ∧ (q : X) ∈ (A p).leftᶜ := by
    have pq : p ≠ q := fun e => lt.ne (congrArg U e)
    have incl : (A p).left ⊆ (A q).left := by
      rw [← (A p).closure_side, ← (A q).closure_side]
      exact closure_mono lt.le
    refine ⟨fun r => pq (Subtype.ext ?_), fun l => pq (Subtype.ext ?_)⟩
    · exact show (p : X) ∈ ({q.val} : Set X) from (A q).seam ▸
        (show (p : X) ∈ (A q).left ∩ (A q).right from ⟨incl (chosen p).1, r⟩)
    · have right : (q : X) ∈ (A p).right := by
        by_contra out
        exact lt.le out (chosen q).2
      exact (show (q : X) ∈ ({p.val} : Set X) from (A p).seam ▸
        (show (q : X) ∈ (A p).left ∩ (A p).right from ⟨l, right⟩)).symm
  have comparable (p q : Raw) : U p ⊆ U q ∨ U q ⊆ U p := by
    by_cases eq : p = q
    · subst q
      exact Or.inl Subset.rfl
    rcases (A p).compatible (A q) (fun eq' => eq (Subtype.ext eq')) with dis | l | r | both
    · exact False.elim (Set.disjoint_left.mp dis (side p).1 (side q).1)
    · exact Or.inl l
    · exact Or.inr r
    · exact False.elim ((show y ∈ U p ∪ U q from both ▸ mem_univ _).elim
        (fun h => h (yr p)) (fun h => h (yr q)))
  have injective : Function.Injective U := by
    intro p q eq
    apply Subtype.ext
    simpa only [U, (A p).front, (A q).front, singleton_eq_singleton_iff] using congrArg frontier eq
  have strictly (p q : Raw) (ne : p ≠ q) : U p ⊂ U q ∨ U q ⊂ U p :=
    (comparable p q).elim (fun h => Or.inl (ssubset_of_subset_of_ne h (injective.ne ne)))
      (fun h => Or.inr (ssubset_of_subset_of_ne h (injective.ne ne.symm)))
  have middle {p q : Raw} (lt : U p ⊂ U q) (fresh : ¬ R.r p.val q.val) :
      ∃ r : Raw, U p ⊂ U r ∧ U r ⊂ U q ∧ ¬ R.r p.val r.val ∧ ¬ R.r q.val r.val := by
    obtain ⟨r, between, pr, qr⟩ := pick p q fresh
    have atP := before lt
    have pxv : p.val ∈ singletonSeparators x q.val := ⟨A p, (side p).1, atP.2⟩
    have onRaw : r ∈ Raw := separators_of_subinterval q.property
      ((singletonSeparators_comm q.val x) ▸ separators_of_subinterval
        ((singletonSeparators_comm x q.val) ▸ pxv) ((singletonSeparators_comm p.val q.val) ▸ between))
    let v : Raw := ⟨r, onRaw⟩
    have vp : v ≠ p := fun eq => pr (congrArg Subtype.val eq ▸ R.refl p.val)
    have vq : v ≠ q := fun eq => qr (congrArg Subtype.val eq ▸ R.refl q.val)
    have onLeft : r ∈ (A q).left := separator_on_connected
      (connected_singleton_side _ _ _ (A q).leftClosed (A q).rightClosed (A q).cover (A q).seam)
      ((A q).closed_half ▸ Or.inr atP.1) (chosen q).1 between
    have onRight : r ∈ (A p).right := separator_on_connected
      (connected_singleton_side _ _ _ (A p).rightClosed (A p).leftClosed
        ((union_comm ..).trans (A p).cover) ((inter_comm ..).trans (A p).seam))
      (chosen p).2 ((show q.val ∈ (A p).left ∪ (A p).right from
        (A p).cover ▸ mem_univ _).resolve_left atP.2) between
    exact ⟨v, (strictly p v vp.symm).resolve_right (fun bad => (before bad).1 onRight),
      (strictly v q vq).resolve_right (fun bad => (before bad).2 onLeft), pr, qr⟩
  let big (p : Raw) := ⋃ (q : Raw) (_ : R.r p.val q.val), U q
  have sub (p : Raw) : U p ⊆ big p := fun z hz => mem_iUnion₂.mpr ⟨p, R.refl _, hz⟩
  have tied {p q : Raw} (h : R.r p.val q.val) : big p = big q := by
    ext z
    constructor <;> rintro hz <;> obtain ⟨r, rel, hr⟩ := mem_iUnion₂.mp hz
    · exact mem_iUnion₂.mpr ⟨r, R.trans (R.symm h) rel, hr⟩
    · exact mem_iUnion₂.mpr ⟨r, R.trans h rel, hr⟩
  have big_le {p q : Raw} (lt : U p ⊂ U q) (fresh : ¬ R.r p.val q.val) : big p ⊆ U q := by
    intro z hz
    obtain ⟨r, rel, hr⟩ := mem_iUnion₂.mp hz
    rcases comparable r q with incl | bad
    · exact incl hr
    · have strict : U q ⊂ U r := ssubset_of_subset_of_ne bad
        (fun eq => fresh ((injective eq).symm ▸ rel))
      have sep : q.val ∈ singletonSeparators p.val r.val := ⟨A q, (before lt).1, (before strict).2⟩
      exact (fresh (convex rel sep)).elim
  have big_lt {p q : Raw} (lt : U p ⊂ U q) (fresh : ¬ R.r p.val q.val) : big p ⊂ big q := by
    obtain ⟨r, pr, rq, npr, _⟩ := middle lt fresh
    exact (lt_of_le_of_lt (big_le pr npr) rq).trans_le (sub q)
  have reflect {p q : Raw} (lt : big p ⊂ big q) : U p ⊂ U q ∧ ¬ R.r p.val q.val := by
    have fresh : ¬ R.r p.val q.val := fun yes => lt.ne (tied yes)
    have diff : p ≠ q := fun eq => fresh (eq ▸ R.refl _)
    exact ⟨(strictly p q diff).resolve_right (fun wrong => lt.asymm (big_lt wrong (fun h => fresh (R.symm h)))),
      fresh⟩
  have ordered : IsChain (· ⊂ ·) (range big) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ diff
    have fresh : ¬ R.r p.val q.val := fun yes => diff (tied yes)
    have ne : p ≠ q := fun eq => diff (congrArg big eq)
    exact (strictly p q ne).elim (fun pq => Or.inl (big_lt pq fresh))
      (fun qp => Or.inr (big_lt qp (fun yes => fresh (R.symm yes))))
  let D := range big
  let _ : LinearOrder D := IsChain.linearOrder ordered
  have interval (p q : D) (lt : p < q) : ∃ r : D, p < r ∧ r < q := by
    obtain ⟨a, ha⟩ := p.property
    obtain ⟨b, hb⟩ := q.property
    have comp : big a ⊂ big b := ha.symm ▸ hb.symm ▸ (show p.val ⊂ q.val from lt)
    obtain ⟨ab, fresh⟩ := reflect comp
    obtain ⟨c, ac, cb, notAC, notBC⟩ := middle ab fresh
    exact ⟨⟨big c, mem_range_self c⟩,
      (show p.val ⊂ big c from ha ▸ big_lt ac notAC),
      (show big c ⊂ q.val from hb ▸ big_lt cb (fun h => notBC (R.symm h)))⟩
  let _ : DenselyOrdered D := ⟨interval⟩
  obtain ⟨a, ar, xa, ya⟩ := pick x y hxy
  let a' : Raw := ⟨a, ar⟩
  obtain ⟨b, bmid, _, ab⟩ := pick x a xa
  let b' : Raw := ⟨b, separators_of_subinterval ar bmid⟩
  let _ : Nontrivial D := ⟨⟨big a', mem_range_self a'⟩, ⟨big b', mem_range_self b'⟩, fun eq => by
    have ne : a' ≠ b' := by
      intro e
      have same : a = b := congrArg (fun u : Raw => (u : X)) e
      exact ab (by rw [← same])
    rcases strictly a' b' ne with l | r
    · exact (big_lt l ab).ne (congrArg Subtype.val eq)
    · exact (big_lt r (fun h => ab (R.symm h))).ne (congrArg Subtype.val eq).symm⟩
  let emb := (Order.embedding_from_countable_to_dense ℚ D).some
  choose f given using fun i : ℚ => (emb i).property
  have nested {i j : ℚ} (lt : i < j) : U (f i) ⊂ U (f j) := by
    apply (reflect ?_).1
    rw [given, given]
    exact emb.strictMono lt
  refine rational.false ⟨fun i => (f i).val, fun i => A (f i), ?_,
    fun i => (side (f i)).1, fun i => (side (f i)).2, nested⟩
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact (nested lt).ne (congrArg U (Subtype.ext eq)) |>.elim
  · exact same
  · exact (nested gt).ne (congrArg U (Subtype.ext eq.symm)) |>.elim

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup

/-- To make the rational cut quotient nontrivial from a global cut, it
suffices to preserve the absence of a fixed class under one finite-cut
successor of a convex invariant relation. -/
theorem rational_nontrivial_of_successor_no_fixed {G T : Type} [GroupLaw G] [Infinite G]
    {ev : T → G} (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (p : Boundary (wordDistance m) (1 : G))
    (cut : ¬ IsPreconnected ({p} : Set (Boundary (wordDistance m) (1 : G)))ᶜ) :
    let Y := Boundary (wordDistance m) (1 : G)
    letI := connected_boundary m C hyp ends
    let β := boundaryAction m C hyp
    (∀ R : Setoid Y, finiteCutSetoid Y ≤ R → R ≤ rationalCutSetoid Y → CutConvex R →
      (∀ g x y, R.r x y → R.r (β g x) (β g y)) →
      (∀ x, ∃ t : T, ¬ R.r x (β (ev t) x)) →
      ∀ x, ∃ t : T, ¬ (finiteCutSuccessor R).r x (β (ev t) x)) →
    Nontrivial (RationalQuot Y) := by
  intro Y β preserve
  let _ : ConnectedSpace (Boundary (wordDistance m) (1 : G)) := connected_boundary m C hyp ends
  obtain ⟨R, above, below, convex, equiv, fixedFree, max⟩ := maximal_cut_relation m C hyp ends wp tf p cut
  have same := max (finiteCutSuccessor R) (le_finiteCutSuccessor R convex)
    (finiteCutSuccessor_le_rational R below) (finiteCutSuccessor_convex R)
    (fun g _ _ h => finiteCutSuccessor_equivariant R (boundaryAction m C hyp g) (equiv g _ _) h)
    (preserve R above below convex equiv fixedFree)
  have rational := stable_cut_relation_eq_rational R convex below same
  obtain ⟨t, diff⟩ := fixedFree p
  rw [rational] at diff
  exact ⟨rationalProjection p, rationalProjection (boundaryAction m C hyp (ev t) p),
    fun eq => diff (Quotient.exact eq)⟩

/-- If a global cut has a trivial rational quotient, finite coarsening
must produce a fixed class that contains all cut points. -/
theorem global_cut_discrete_alternative {G T : Type} [GroupLaw G] [Infinite G]
    {ev : T → G} (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (p : Boundary (wordDistance m) (1 : G))
    (cut : ¬ IsPreconnected ({p} : Set (Boundary (wordDistance m) (1 : G)))ᶜ) :
    let Y := Boundary (wordDistance m) (1 : G)
    letI := connected_boundary m C hyp ends
    let β := boundaryAction m C hyp
    Nontrivial (RationalQuot Y) ∨
      ∃ R : Setoid Y, finiteCutSetoid Y ≤ R ∧ R ≤ rationalCutSetoid Y ∧ CutConvex R ∧
        (∀ g x y, R.r x y → R.r (β g x) (β g y)) ∧
        (∀ x, ∃ t : T, ¬ R.r x (β (ev t) x)) ∧
        ∃ x : Y, (∀ t : T, (finiteCutSuccessor R).r x (β (ev t) x)) ∧
          ∀ z : Y, (¬ IsPreconnected ({z} : Set Y)ᶜ) → (finiteCutSuccessor R).r x z := by
  classical
  let _ : ConnectedSpace (Boundary (wordDistance m) (1 : G)) := connected_boundary m C hyp ends
  by_cases non : Nontrivial (RationalQuot (Boundary (wordDistance m) (1 : G)))
  · exact Or.inl non
  right
  by_contra fail
  apply non (rational_nontrivial_of_successor_no_fixed m C hyp ends wp tf p cut ?_)
  intro R a b convex equiv avoids x
  by_contra fixed
  push Not at fixed
  exact fail ⟨R, a, b, convex, equiv, avoids, x, fixed,
    fixed_cut_successor_contains_all_cuts m C hyp ends wp tf p cut R equiv x fixed⟩

#print axioms global_cut_discrete_alternative
#print axioms stable_cut_relation_eq_rational
#print axioms rational_nontrivial_of_successor_no_fixed
end WellNestedWordProblem.Geometry.RayBoundary
