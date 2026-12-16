import WNGraphCutCochains
import WNGraphControlledCuts
import WNGeometrySchreierPaths
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! A finite separating cut carries two proper tails on its opposite
sides and a connecting walk of signed crossing count one. -/

namespace WellNestedWordProblem.GraphEnds

open SimpleGraph Filter
open WellNestedWordProblem.Geometry.Schreier (ProperPath)

variable {V : Type} {D : SimpleGraph V}

/-- Locally finite preconnected infinite graphs have an injective ray
starting at any vertex. Take coordinate limits of arbitrarily long
shortest paths, using the same ultrafilter for every coordinate. -/
theorem injective_ray_of_infinite [D.LocallyFinite] [Infinite V] (connected : D.Preconnected) (o : V) :
    ∃ r : ℕ → V, Function.Injective r ∧ r 0 = o ∧ ∀ n, D.Adj (r n) (r (n+1)) := by
  classical
  choose target outside using fun n : ℕ => (finite_walkBall (D := D) o n).infinite_compl.nonempty
  choose p paths _ using fun n => (connected o (target n)).exists_path_of_dist
  have long (n : ℕ) : n < (p n).length := by
    by_contra! small
    exact outside n ⟨p n,small⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have beyond (i : ℕ) : ∀ᶠ n in U, i ≤ n :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  have limit (i : ℕ) : ∃ v : V, ∀ᶠ n in U, (p n).getVert i = v := by
    have inBall : ∀ᶠ n in U, ∃ v ∈ walkBall D o i, (p n).getVert i = v :=
      Filter.Eventually.of_forall (fun n =>
        ⟨_,⟨(p n).take i,by rw [Walk.take_length]; exact inf_le_left⟩,rfl⟩)
    obtain ⟨v,_,stable⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_walkBall o i)).mp inBall
    exact ⟨v,stable⟩
  choose r stable using limit
  refine ⟨r,?_,?_,?_⟩
  · intro i j equal
    obtain ⟨n,h,hi,hj⟩ := ((beyond (max i j)).and ((stable i).and (stable j))).exists
    exact (paths n).getVert_injOn
      ((le_max_left i j).trans (h.trans (long n).le))
      ((le_max_right i j).trans (h.trans (long n).le))
      (hi.trans (equal.trans hj.symm))
  · obtain ⟨n,h⟩ := (stable 0).exists
    exact h.symm.trans (p n).getVert_zero
  · intro i
    obtain ⟨n,h,hi,hj⟩ := ((beyond (i+1)).and ((stable i).and (stable (i+1)))).exists
    rw [← hi,← hj]
    exact (p n).adj_getVert_succ (Nat.lt_of_succ_le (h.trans (long n).le))

private theorem proper_path_inside_component [D.LocallyFinite]
    {B : Finset V} (C : D.ComponentCompl B) (infinite : C.supp.Infinite) :
    ∃ r : ProperPath D, ∀ n, r.atV n ∈ C := by
  classical
  let vertices := ConnectedComponent.supp C
  let Y : SimpleGraph vertices := C.toSimpleGraph
  let proj (x : vertices) : V := x.val.val
  have injective : Function.Injective proj := fun _ _ h => Subtype.ext (Subtype.ext h)
  have preserves {x y : vertices} (edge : Y.Adj x y) : D.Adj (proj x) (proj y) := edge
  let _ : Y.LocallyFinite := fun u => by
    have small : (Y.neighborSet u).Finite :=
      ((Set.toFinite (D.neighborSet (proj u))).preimage injective.injOn).subset
        (fun _ h => preserves h)
    exact small.fintype
  let lift (x : (C : Set V)) : vertices :=
    ⟨⟨x.val,x.property.choose⟩,x.property.choose_spec⟩
  let _ : Infinite (C : Set V) := infinite.to_subtype
  let _ : Infinite vertices := Infinite.of_injective lift (fun _ _ eq => Subtype.ext (congrArg proj eq))
  let connected := C.connected_toSimpleGraph
  obtain ⟨r,inj,_,step⟩ := injective_ray_of_infinite connected.preconnected connected.nonempty.some
  let path : ProperPath D := {
    atV := fun n => proj (r n)
    step := fun n => Or.inr (preserves (step n))
    escape := by
      intro F
      let finite := F.finite_toSet.preimage (injective.comp inj).injOn
      let times := finite.toFinset
      refine ⟨times.sup id + 1,fun n large hit => ?_⟩
      have le := Finset.le_sup (f := id) (finite.mem_toFinset.mpr hit)
      exact (Nat.not_succ_le_self _ (large.trans le)) }
  exact ⟨path,fun n => ⟨(r n).val.property,(r n).property⟩⟩

/-- Proper paths in the two sides, joined by a walk of signed crossing
count one. Each proper tail lies entirely on its own side. -/
theorem FiniteCut.exists_crossing_between_proper_paths [D.LocallyFinite] {S : Set V}
    (cut : FiniteCut D S) (connected : D.Preconnected) :
    ∃ r s : ProperPath D, (∀ n, r.atV n ∉ S) ∧ (∀ n, s.atV n ∈ S) ∧
      ∃ p : D.Walk (r.atV 0) (s.atV 0),
        (p.darts.map (fun d => crossingNumber S d.fst d.snd)).sum = 1 := by
  obtain ⟨_,C,E,ic,left,ie,right⟩ := cut.exists_separated_components connected
  obtain ⟨r,rside⟩ := proper_path_inside_component E ie
  obtain ⟨s,sside⟩ := proper_path_inside_component C ic
  have outside (n : ℕ) : r.atV n ∉ S := right (rside n)
  have inside (n : ℕ) : s.atV n ∈ S := left (sside n)
  obtain ⟨p⟩ := connected (r.atV 0) (s.atV 0)
  exact ⟨r,s,outside,inside,p,by rw [sum_crossingNumbers]; simp [crossingNumber,cutValue,outside,inside]⟩

/-- A proper doubly infinite vertex path, allowing pauses. -/
structure ProperLine (D : SimpleGraph V) where
  atV : ℤ → V
  step : ∀ i, atV i = atV (i+1) ∨ D.Adj (atV i) (atV (i+1))
  escape : ∀ F : Finset V, ∃ N : ℕ, ∀ i, N ≤ i.natAbs → atV i ∉ F

private def lineVertex (r s : ProperPath D) (p : D.Walk (r.atV 0) (s.atV 0)) : ℤ → V
  | .negSucc n => r.atV (n+1)
  | .ofNat n => if n ≤ p.length then p.getVert n else s.atV (n - p.length)

private theorem lineVertex_at_tail (r s : ProperPath D) (p : D.Walk (r.atV 0) (s.atV 0))
    {n : ℕ} (past : p.length ≤ n) :
    lineVertex r s p (.ofNat n) = s.atV (n - p.length) := by
  by_cases same : n = p.length
  · subst n
    simp [lineVertex]
  · simp [lineVertex,(lt_of_le_of_ne past (Ne.symm same)).not_ge]

private def joinProperPaths (r s : ProperPath D)
    (p : D.Walk (r.atV 0) (s.atV 0)) : ProperLine D where
  atV := lineVertex r s p
  step i := by
    cases i with
    | ofNat n =>
      change lineVertex r s p (.ofNat n) = lineVertex r s p (.ofNat (n+1)) ∨
        D.Adj (lineVertex r s p (.ofNat n)) (lineVertex r s p (.ofNat (n+1)))
      by_cases before : n < p.length
      · have hn := before.le
        have hn' := Nat.succ_le_of_lt before
        simpa only [lineVertex,ite_eq_left hn,ite_eq_left hn'] using
          (Or.inr (p.adj_getVert_succ before) : _ ∨ _)
      · have hn : p.length ≤ n := Nat.le_of_not_gt before
        rw [lineVertex_at_tail r s p hn,lineVertex_at_tail r s p (hn.trans (Nat.le_succ n)),
          show n+1-p.length = n-p.length+1 by omega]
        exact s.step _
    | negSucc n =>
      cases n with
      | zero =>
        have first : lineVertex r s p (.ofNat 0) = r.atV 0 := by simp [lineVertex]
        change r.atV (0+1) = lineVertex r s p (.ofNat 0) ∨
          D.Adj (r.atV (0+1)) (lineVertex r s p (.ofNat 0))
        rw [first]
        exact (r.step 0).elim (fun eq => Or.inl eq.symm) (fun adj => Or.inr adj.symm)
      | succ n =>
        change r.atV (n+1+1) = r.atV (n+1) ∨ D.Adj (r.atV (n+1+1)) (r.atV (n+1))
        exact (r.step (n+1)).elim (fun eq => Or.inl eq.symm) (fun adj => Or.inr adj.symm)
  escape F := by
    obtain ⟨M,left⟩ := r.escape F
    obtain ⟨N,right⟩ := s.escape F
    refine ⟨max M (N+p.length),fun i large => ?_⟩
    cases i with
    | ofNat n =>
      change max M (N+p.length) ≤ n at large
      have pass := (le_max_right M (N+p.length)).trans large
      rw [lineVertex_at_tail r s p (by omega)]
      exact right _ (by omega)
    | negSucc n =>
      change max M (N+p.length) ≤ n+1 at large
      exact left _ ((le_max_left M (N+p.length)).trans large)

/-- Signed crossing count along a finite interval of a line. -/
noncomputable def intervalCrossingCount (S : Set V) (r : ℤ → V) (start : ℤ) (length : ℕ) : ℤ :=
  ((List.range length).map (fun i : ℕ =>
    crossingNumber S (r (start+(i : ℤ))) (r (start+(i : ℤ)+1)))).sum

theorem intervalCrossingCount_eq (S : Set V) (r : ℤ → V) (start : ℤ) (n : ℕ) :
    intervalCrossingCount S r start n = crossingNumber S (r start) (r (start+n)) := by
  unfold intervalCrossingCount
  induction n with
  | zero => simp [crossingNumber]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_singleton,List.sum_singleton,crossingNumber]
    have next : start + ((n+1 : ℕ) : ℤ) = start + (n : ℤ) + 1 := by omega
    rw [next]
    omega

/-- A proper line whose negative tail lies outside the cut and whose positive tail lies inside. -/
theorem FiniteCut.exists_properLine_with_tails [D.LocallyFinite] {S : Set V}
    (cut : FiniteCut D S) (connected : D.Preconnected) :
    ∃ line : ProperLine D, ∃ N : ℕ,
      (∀ l : ℕ, line.atV (.negSucc l) ∉ S) ∧ (∀ n : ℕ, N ≤ n → line.atV (n : ℤ) ∈ S) := by
  obtain ⟨r,s,outside,inside,p,_⟩ := cut.exists_crossing_between_proper_paths connected
  let line := joinProperPaths r s p
  refine ⟨line, p.length, fun l => outside (l+1), fun n past => ?_⟩
  change lineVertex r s p (.ofNat n) ∈ S
  rw [lineVertex_at_tail r s p past]
  exact inside _

/-- Every sufficiently long interval joining the two tails of this proper
line has signed crossing count one. -/
theorem FiniteCut.exists_properLine_crossing [D.LocallyFinite] {S : Set V}
    (cut : FiniteCut D S) (connected : D.Preconnected) :
    ∃ line : ProperLine D, ∃ N : ℕ, ∀ l r : ℕ, N ≤ r →
      intervalCrossingCount S line.atV (.negSucc l) (l+r+1) = 1 := by
  obtain ⟨line, N, outside, inside⟩ := cut.exists_properLine_with_tails connected
  refine ⟨line, N, fun l n past => ?_⟩
  have endpoint : Int.negSucc l + ((l+n+1 : ℕ) : ℤ) = (n : ℤ) := by omega
  rw [intervalCrossingCount_eq,endpoint]
  simp [crossingNumber, cutValue, outside l, inside n past]

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.exists_crossing_between_proper_paths
#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.exists_properLine_crossing
