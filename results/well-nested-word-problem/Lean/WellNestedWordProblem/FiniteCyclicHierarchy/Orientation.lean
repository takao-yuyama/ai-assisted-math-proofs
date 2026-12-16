import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Coherent orientations point toward a vertex or an end of a tree.
All directed paths starting at neighboring vertices merge. As a result,
a common forward ray determines the entire orientation, and three
distinct orientations have a unique median vertex. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open SimpleGraph Function
variable {V : Type} {X : SimpleGraph V}

/-- Every edge is directed one way, and a vertex has at most one outgoing
edge. A vertex with no outgoing edge is the sink. -/
@[ext] structure TreeOrientation (X : SimpleGraph V) where
  forward : V → V → Prop
  adjacent : ∀ ⦃x y⦄, forward x y → X.Adj x y
  single : ∀ ⦃x y z⦄, forward x y → forward x z → y = z
  opposite : ∀ ⦃x y⦄, X.Adj x y → (forward x y ↔ ¬ forward y x)

namespace TreeOrientation

variable (A B C : TreeOrientation X)

def Sink (v : V) : Prop := ∀ w, ¬ A.forward v w

noncomputable def next (v : V) : V := by
  classical
  exact if h : ∃ w, A.forward v w then h.choose else v

theorem next_eq {x y : V} (step : A.forward x y) : A.next x = y := by
  classical
  have found : ∃ z, A.forward x z := ⟨y, step⟩
  simp only [next, dite_eq_left found]
  exact A.single found.choose_spec step

theorem next_of_sink {x : V} (sink : A.Sink x) : A.next x = x := by
  classical
  have none : ¬ ∃ w, A.forward x w := fun ⟨w, hw⟩ => sink w hw
  simp [next, none]

theorem forward_of_next_ne {x : V} (ne : A.next x ≠ x) : A.forward x (A.next x) := by
  classical
  by_cases found : ∃ w, A.forward x w
  · simpa only [next, dite_eq_left found] using found.choose_spec
  · exact (ne (A.next_of_sink (fun w hw => found ⟨w, hw⟩))).elim

noncomputable def ray (x : V) (n : ℕ) : V := A.next^[n] x

theorem ray_zero (x : V) : A.ray x 0 = x := rfl

theorem ray_succ (x : V) (n : ℕ) : A.ray x (n + 1) = A.next (A.ray x n) :=
  Function.iterate_succ_apply' _ _ _

theorem ray_succ_start (x : V) (n : ℕ) : A.ray x (n + 1) = A.ray (A.next x) n :=
  Function.iterate_succ_apply _ _ _

theorem ray_add (x : V) (n k : ℕ) : A.ray x (n + k) = A.ray (A.ray x n) k := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply _ _ _ _

theorem ray_of_sink {x : V} (sink : A.Sink x) (n : ℕ) : A.ray x n = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ray_succ, ih, A.next_of_sink sink]

private def Meets (x y : V) : Prop := ∃ i j, A.ray x i = A.ray y j

private theorem Meets.trans {A : TreeOrientation X} {x y z : V}
    (xy : A.Meets x y) (yz : A.Meets y z) : A.Meets x z := by
  obtain ⟨i, j, u⟩ := xy
  obtain ⟨k, l, v⟩ := yz
  refine ⟨i + k, l + j, ?_⟩
  rw [A.ray_add x, A.ray_add z, u, ← v, ← A.ray_add y, ← A.ray_add y, Nat.add_comm j k]

theorem rays_meet (tree : X.IsTree) (x y : V) : ∃ i j, A.ray x i = A.ray y j := by
  obtain ⟨p⟩ := tree.connected x y
  induction p with
  | nil => exact ⟨0, 0, rfl⟩
  | @cons x y z step p ih =>
    have first : A.Meets x y := by
      by_cases f : A.forward x y
      · exact ⟨1, 0, A.next_eq f⟩
      · exact ⟨0, 1, (A.next_eq ((A.opposite step.symm).mpr f)).symm⟩
    exact first.trans ih

theorem sink_unique (tree : X.IsTree) {x y : V} (hx : A.Sink x) (hy : A.Sink y) : x = y := by
  obtain ⟨i, j, same⟩ := A.rays_meet tree x y
  rwa [A.ray_of_sink hx i, A.ray_of_sink hy j] at same

def Follows {x y : V} (p : X.Walk x y) : Prop :=
  ∀ e ∈ p.darts, A.forward e.fst e.snd

theorem follows_isPath (tree : X.IsTree) {x y : V} (p : X.Walk x y)
    (directed : A.Follows p) : p.IsPath := by
  apply (tree.isAcyclic.isPath_iff_isChain p).mpr
  induction p with
  | nil => simp
  | @cons x y z edge p ih =>
    have tail : A.Follows p := fun e he => directed e (List.mem_cons_of_mem _ he)
    have head : A.forward x y := directed ⟨(x, y), edge⟩ (by simp)
    cases p with
    | nil => simp
    | @cons _ u _ step q =>
      have second : A.forward y u := tail ⟨(y, u), step⟩ (by simp)
      simp only [Walk.edges_cons, List.isChain_cons_cons]
      exact ⟨fun eq => (Sym2.eq_iff.mp eq).elim (fun h => edge.ne h.1)
        (fun h => (A.opposite edge).mp head (h.1.symm ▸ second)), ih tail⟩

theorem walk_ray (x : V) (n : ℕ) :
    ∃ p : X.Walk x (A.ray x n), A.Follows p ∧ (0 < n → p.getVert 1 = A.next x) := by
  induction n generalizing x with
  | zero => exact ⟨.nil, fun _ h => (List.not_mem_nil h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    by_cases sink : A.Sink x
    · rw [A.ray_of_sink sink]
      exact ⟨.nil, fun _ h => (List.not_mem_nil h).elim, fun _ => (A.next_of_sink sink).symm⟩
    · have found : ∃ w, A.forward x w := by
        simpa only [Sink, not_forall, not_not] using sink
      obtain ⟨y, arrow⟩ := found
      rw [ray_succ_start, A.next_eq arrow]
      obtain ⟨p, follows, _⟩ := ih y
      refine ⟨.cons (A.adjacent arrow) p, ?_, fun _ => by simp⟩
      intro e he
      simp only [Walk.darts_cons, List.mem_cons] at he
      rcases he with rfl | later
      · exact arrow
      · exact follows _ later

/-- A common ray from one starting point determines the orientation
throughout the tree. This also applies to a ray eventually at a sink. -/
theorem eq_of_common_ray (tree : X.IsTree) (o : V) (same : ∀ n, A.ray o n = B.ray o n) : A = B := by
  have values (x : V) : A.next x = B.next x := by
    obtain ⟨i, j, a⟩ := A.rays_meet tree x o
    obtain ⟨k, l, b⟩ := B.rays_meet tree x o
    let n := i + l + 1
    let m := k + j + 1
    have endEq : A.ray x n = B.ray x m := by
      have ah : A.ray x n = A.ray o (j + l + 1) := by
        dsimp [n]
        rw [Nat.add_assoc, A.ray_add x, a, ← A.ray_add o, ← Nat.add_assoc]
      have bh : B.ray x m = B.ray o (l + j + 1) := by
        dsimp [m]
        rw [Nat.add_assoc, B.ray_add x, b, ← B.ray_add o, ← Nat.add_assoc]
      rw [ah, bh, same, Nat.add_comm j l]
    obtain ⟨p, hp, stepP⟩ := A.walk_ray x n
    have existsQ : ∃ q : X.Walk x (A.ray x n), B.Follows q ∧ (0 < m → q.getVert 1 = B.next x) := by
      rw [endEq]
      exact B.walk_ray x m
    obtain ⟨q, hq, stepQ⟩ := existsQ
    have eq : (⟨p, A.follows_isPath tree p hp⟩ : X.Path x (A.ray x n)) =
        ⟨q, B.follows_isPath tree q hq⟩ := (tree.isAcyclic.subsingleton_path _ _).elim _ _
    exact (stepP (by dsimp [n]; omega)).symm.trans
      ((congrArg (fun p : X.Path x (A.ray x n) => p.val.getVert 1) eq).trans
        (stepQ (by dsimp [m]; omega)))
  apply TreeOrientation.ext
  funext x y
  apply propext
  constructor
  · intro arrow
    have next := (values x).symm.trans (A.next_eq arrow)
    exact next ▸ B.forward_of_next_ne (next.symm ▸ (A.adjacent arrow).ne.symm)
  · intro arrow
    have next := (values x).trans (B.next_eq arrow)
    exact next ▸ A.forward_of_next_ne (next.symm ▸ (B.adjacent arrow).ne.symm)

def majority : TreeOrientation X where
  forward x y := (A.forward x y ∧ B.forward x y) ∨ (B.forward x y ∧ C.forward x y) ∨
      (C.forward x y ∧ A.forward x y)
  adjacent := by rintro x y (h|h|h); exact A.adjacent h.1; exact B.adjacent h.1; exact C.adjacent h.1
  single := by
    rintro x y z (ab|bc|ca) (ab'|bc'|ca')
    · exact A.single ab.1 ab'.1
    · exact B.single ab.2 bc'.1
    · exact A.single ab.1 ca'.2
    · exact B.single bc.1 ab'.2
    · exact B.single bc.1 bc'.1
    · exact C.single bc.2 ca'.1
    · exact A.single ca.2 ab'.1
    · exact C.single ca.1 bc'.2
    · exact C.single ca.1 ca'.1
  opposite := by
    intro x y edge
    simp only [(A.opposite edge), (B.opposite edge), (C.opposite edge)]
    tauto

/-- The median is the vertex at which no two orientations have a common
outgoing edge. -/
def Median (v : V) : Prop := (A.majority B C).Sink v

private theorem majority_has_sink (tree : X.IsTree)
    (ab : A = B → ∃ x, A.Sink x) (bc : B = C → ∃ x, B.Sink x) (ac : A = C → ∃ x, A.Sink x) :
    ∃ v, A.Median B C v := by
  classical
  let M := A.majority B C
  by_contra no
  have every (v : V) : ∃ w, M.forward v w := by
    by_contra h
    exact no ⟨v, fun w hw => h ⟨w, hw⟩⟩
  let o := tree.connected.nonempty.some
  let r := M.ray o
  have step (n : ℕ) : M.forward (r n) (r (n + 1)) := by
    obtain ⟨w, arrow⟩ := every (r n)
    simpa only [r, M.ray_succ, M.next_eq arrow] using arrow
  have later {D : TreeOrientation X} {n : ℕ} (miss : ¬ D.forward (r n) (r (n + 1))) :
      ∀ k, n ≤ k → ¬ D.forward (r k) (r (k + 1)) := by
    intro k le
    induction k, le using Nat.le_induction with
    | base => exact miss
    | succ k _ ih =>
      have back := (D.opposite (M.adjacent (step k)).symm).mpr ih
      intro advance
      have turn := D.single back advance
      have falseBack := (M.opposite (M.adjacent (step k))).mp (step k)
      exact falseBack (turn.symm ▸ step (k + 1))
  let follows (D : TreeOrientation X) := ∀ n, D.forward (r n) (r (n + 1))
  have eqRay (D : TreeOrientation X) (tracks : follows D) (n : ℕ) : D.ray o n = r n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [D.ray_succ, ih, D.next_eq (tracks n)]
  have oneOf (D E : TreeOrientation X)
      (test : ∀ n, ¬ D.forward (r n) (r (n + 1)) → ¬ E.forward (r n) (r (n + 1)) → False) :
      follows D ∨ follows E := by
    by_contra both
    obtain ⟨notD, notE⟩ := not_or.mp both
    obtain ⟨i, mi⟩ := not_forall.mp notD
    obtain ⟨j, mj⟩ := not_forall.mp notE
    exact test (max i j) (later mi _ (Nat.le_max_left ..)) (later mj _ (Nat.le_max_right ..))
  have fa : follows A ∨ follows B :=
    oneOf A B (fun n noA noB => (step n).elim (fun h => noA h.1)
      (fun h => h.elim (fun h => noB h.1) (fun h => noA h.2)))
  have fb : follows B ∨ follows C :=
    oneOf B C (fun n noB noC => (step n).elim (fun h => noB h.2)
      (fun h => h.elim (fun h => noB h.1) (fun h => noC h.1)))
  have fc : follows A ∨ follows C :=
    oneOf A C (fun n noA noC => (step n).elim (fun h => noA h.1)
      (fun h => h.elim (fun h => noC h.2) (fun h => noC h.1)))
  have eq (D E : TreeOrientation X) (d : follows D) (e : follows E) : D = E :=
    D.eq_of_common_ray E tree o (fun n => (eqRay D d n).trans (eqRay E e n).symm)
  have noSink (D : TreeOrientation X) (d : follows D) (sink : ∃ x, D.Sink x) : False := by
    obtain ⟨v, stopped⟩ := sink
    obtain ⟨i, j, meet⟩ := D.rays_meet tree o v
    rw [eqRay D d i, D.ray_of_sink stopped j] at meet
    have next := D.next_eq (d i)
    rw [meet, D.next_of_sink stopped] at next
    exact (M.adjacent (step i)).ne (meet.trans next)
  rcases fa with ha | hb
  · exact fb.elim (fun hb => noSink A ha (ab (eq A B ha hb))) (fun hc => noSink A ha (ac (eq A C ha hc)))
  · exact fc.elim (fun ha => noSink A ha (ab (eq A B ha hb))) (fun hc => noSink B hb (bc (eq B C hb hc)))

/-- Coincident orientations in a triple are allowed when they point to a
vertex. In that case the marked points can still be distinguished. -/
theorem unique_median_of_no_common_end (tree : X.IsTree)
    (ab : A = B → ∃ x, A.Sink x) (bc : B = C → ∃ x, B.Sink x) (ac : A = C → ∃ x, A.Sink x) :
    ∃! v, A.Median B C v := by
  obtain ⟨v, sink⟩ := A.majority_has_sink B C tree ab bc ac
  exact ⟨v, sink, fun _ h => (A.majority B C).sink_unique tree h sink⟩

theorem unique_median (tree : X.IsTree) (ab : A ≠ B) (bc : B ≠ C) (ac : A ≠ C) :
    ∃! v, A.Median B C v :=
  A.unique_median_of_no_common_end B C tree (fun h => (ab h).elim) (fun h => (bc h).elim)
    (fun h => (ac h).elim)

end TreeOrientation
end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation.unique_median
