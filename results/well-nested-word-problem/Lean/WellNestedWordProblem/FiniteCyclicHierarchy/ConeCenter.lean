import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionLocal
import WellNestedWordProblem.FiniteCyclicHierarchy.StableLive

/-! A finite minimal live set of faces has a common point on all its
spoke corridors at which at least one face has distinct outer tags.
The two rays used to find that point may end at sinks. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (tag)
open WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs

namespace TreeOrientation

variable {V : Type} {X : SimpleGraph V} (A B : TreeOrientation X)

theorem between_ray {v : V} (h : A.Between B v) (i : ℕ) :
    A.Between B (A.ray v i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [A.ray_succ]
    by_cases eq : A.next (A.ray v i) = A.ray v i
    · rwa [eq]
    exact A.between_next B ih (A.forward_of_next_ne eq)

end TreeOrientation

namespace Placement

variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G}
variable (L : Placement P S) {α : Type} {W : Finset α}

/-- Move toward the center to merge the corridors one face at a time. -/
private theorem common_between (c : P.V) (x y : α → P.V)
    (face : ∀ i ∈ W, P.complex.face c (x i) (y i)) :
    ∃ m, ∀ i ∈ W, (L.route c).Between (L.route (x i)) m ∧
      (L.route c).Between (L.route (y i)) m := by
  classical
  let A := L.route c
  induction W using Finset.induction_on with
  | empty => exact ⟨S.tree.root, by simp⟩
  | @insert i U _ ih =>
    obtain ⟨m, med, _⟩ := L.exists_median (face i (Finset.mem_insert_self _ _))
    obtain ⟨left, _, right⟩ := A.median_between _ _ med
    obtain ⟨n, rest⟩ := ih (fun j hj => face j (Finset.mem_insert_of_mem hj))
    obtain ⟨r, s, meet⟩ := A.rays_meet S.isTree m n
    refine ⟨A.ray m r, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact ⟨A.between_ray _ left r, A.between_ray _ ((A.between_comm _).mpr right) r⟩
    rw [meet]
    exact ⟨A.between_ray _ (rest j old).1 s, A.between_ray _ (rest j old).2 s⟩

private theorem next_eq_of_tag_eq {m : S.V} {x y : P.V}
    (same : tag (L.branch m) x = tag (L.branch m) y) :
    (L.route x).next m = (L.route y).next m := by
  cases hx : L.branch m x with
  | none =>
    cases hy : L.branch m y with
    | none => rw [(L.route x).next_of_sink (L.branch_eq_none.mp hx),
        (L.route y).next_of_sink (L.branch_eq_none.mp hy)]
    | some d => simp [tag, hx, hy] at same
  | some d =>
    cases hy : L.branch m y with
    | none => simp [tag, hx, hy] at same
    | some e =>
      have eq : (Sum.inr d : P.V ⊕ L.Direction m) = Sum.inr e := by
        simpa only [tag, hx, hy, Option.elim_some] using same
      rw [(L.route x).next_eq (L.branch_eq_some.mp hx),
        (L.route y).next_eq (L.branch_eq_some.mp hy), Sum.inr.inj eq]

/-- If all outer tags coincide face by face, minimality propagates this
equality around the cone. Thus advancing toward one outer vertex stays
on every spoke. Its ray meets the ray from the median of its own face,
where the two outer tags must differ. -/
theorem exists_cone_center_of_follows {R : α → α → Prop} (live : MinimalLive R W)
    (c : P.V) (x y : α → P.V) (face : ∀ i ∈ W, P.complex.face c (x i) (y i))
    (follow : ∀ i ∈ W, ∀ j ∈ W, R i j → y i = x j) :
    ∃ m, (∀ i ∈ W, (L.route c).Between (L.route (x i)) m ∧
      (L.route c).Between (L.route (y i)) m) ∧
      ∃ i ∈ W, tag (L.branch m) (x i) ≠ tag (L.branch m) (y i) := by
  classical
  let common (m : S.V) := ∀ i ∈ W, (L.route c).Between (L.route (x i)) m ∧
    (L.route c).Between (L.route (y i)) m
  obtain ⟨o, start⟩ := L.common_between c x y face
  obtain ⟨a, ha⟩ := live.live.1
  let B := L.route (x a)
  by_contra none
  have same (m) (h : common m) (i) (hi : i ∈ W) :
      tag (L.branch m) (x i) = tag (L.branch m) (y i) :=
    Classical.byContradiction (fun ne => none ⟨m, h, i, hi, ne⟩)
  have advance (m) (h : common m) : common (B.next m) := by
    have all : ∀ i ∈ W, tag (L.branch m) (x a) = tag (L.branch m) (x i) := by
      refine live.propagate _ ⟨a, ha, rfl⟩ ?_
      intro i hi eq
      obtain ⟨j, hj, step⟩ := live.live.2 i hi
      refine ⟨j, hj, step, ?_⟩
      rw [← follow i hi j hj step]
      exact eq.trans (same m h i hi)
    have advance_one (v : P.V) (old : (L.route c).Between (L.route v) m)
        (eq : tag (L.branch m) (x a) = tag (L.branch m) v) :
        (L.route c).Between (L.route v) (B.next m) := by
      have next : B.next m = (L.route v).next m := L.next_eq_of_tag_eq eq
      rw [next]
      exact ((L.route c).between_comm _).mpr
        ((L.route v).between_ray _ (((L.route c).between_comm _).mp old) 1)
    intro i hi
    exact ⟨advance_one _ (h i hi).1 (all i hi),
      advance_one _ (h i hi).2 ((all i hi).trans (same m h i hi))⟩
  have stays (n : ℕ) : common (B.ray o n) := by
    induction n with
    | zero => exact start
    | succ n ih => rw [B.ray_succ]; exact advance _ ih
  obtain ⟨u, med, _⟩ := L.exists_median (face a ha)
  obtain ⟨r, s, meet⟩ := B.rays_meet S.isTree o u
  have outer := ((L.route c).median_between _ _ med).2.1
  have here : B.Between (L.route (y a)) (B.ray o r) := by
    rw [meet]
    exact B.between_ray _ outer s
  exact L.distinct_tags_of_between (P.complex.side (P.complex.rotate (face a ha))).ne
    here (same _ (stays r) a ha)

theorem exists_cone_center {W : Finset P.Face}
    (live : MinimalLive (fun p q : P.Face => p.val.1 = q.val.1 ∧
      p.val.2.2 = q.val.2.1 ∧ p.val.2.1 ≠ q.val.2.2) W) :
    ∃ m, (∀ p ∈ W, (L.route p.val.1).Between (L.route p.val.2.1) m ∧
      (L.route p.val.1).Between (L.route p.val.2.2) m) ∧
      ∃ p ∈ W, tag (L.branch m) p.val.2.1 ≠ tag (L.branch m) p.val.2.2 := by
  obtain ⟨a, ha⟩ := live.live.1
  have center : ∀ p ∈ W, p.val.1 = a.val.1 := by
    refine live.propagate _ ⟨a, ha, rfl⟩ ?_
    intro p hp eq
    obtain ⟨q, hq, step⟩ := live.live.2 p hp
    exact ⟨q, hq, step, step.1.symm.trans eq⟩
  obtain ⟨m, common, survives⟩ := L.exists_cone_center_of_follows live a.val.1
    (fun p => p.val.2.1) (fun p => p.val.2.2)
    (fun p hp => by rw [← center p hp]; exact p.property)
    (fun _ _ _ _ step => step.2.1)
  refine ⟨m, fun p hp => ?_, survives⟩
  rw [center p hp]
  exact common p hp

end Placement
end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Placement.exists_cone_center
