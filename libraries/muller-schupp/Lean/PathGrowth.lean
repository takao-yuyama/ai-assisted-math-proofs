import GroupComparisons

/-! Growth from conjugating finitely many seeds along paths in a finite graph. -/
namespace MullerSchupp.PathGrowth

open MullerSchupp.GroupComparisons
variable {G V : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

theorem inv_left (a b : G) : ι a ⋆ (a ⋆ b) = b := by
  rw [← GroupLaw.assoc, GroupLaw.inv_mul, GroupLaw.one_mul]

theorem inv_left' (a b : G) : a ⋆ (ι a ⋆ b) = b := by
  rw [← GroupLaw.assoc, GroupLaw.mul_inv, GroupLaw.one_mul]

theorem inv_unique {a b : G} (h : a ⋆ b = 𝟙) : b = ι a := by
  calc b = ι a ⋆ (a ⋆ b) := (inv_left a b).symm
       _ = ι a := by simp [h]

theorem inv_invol (a : G) : ι (ι a) = a := (inv_unique (GroupLaw.inv_mul a)).symm

theorem inv_product (a b : G) : ι (a ⋆ b) = ι b ⋆ ι a := by
  apply Eq.symm
  apply inv_unique
  simp [GroupLaw.assoc, inv_left']

def conj (a x : G) := a ⋆ x ⋆ ι a

theorem conj_mul (a x y : G) : conj a (x ⋆ y) = conj a x ⋆ conj a y := by
  simp [conj, GroupLaw.assoc, inv_left]

theorem conj_inv (a x : G) : conj a (ι x) = ι (conj a x) := by
  simp [conj, inv_product, inv_invol, GroupLaw.assoc]

theorem conj_comp (a b x : G) : conj a (conj b x) = conj (a ⋆ b) x := by
  simp [conj, inv_product, GroupLaw.assoc]

theorem conj_injective (a : G) {x y : G} (h : conj a x = conj a y) : x = y := by
  have e := congrArg (conj (ι a)) h
  simpa [conj, inv_invol, GroupLaw.assoc, inv_left] using e

/-- Only these three standard properties of word length are needed. -/
structure WordLength (G : Type) [GroupLaw G] where
  len : G → Nat
  unit : len 𝟙 = 0
  mult : ∀ a b, len (a ⋆ b) ≤ len a + len b
  inverse : ∀ a, len (ι a) = len a

private theorem WordLength.conjugate (w : WordLength G) (a x : G) :
    w.len (conj a x) ≤ w.len x + 2 * w.len a := by
  have h := w.mult (a ⋆ x) (ι a)
  have h' := w.mult a x
  rw [w.inverse] at h
  change w.len (a ⋆ x ⋆ ι a) ≤ _
  omega

inductive Span (xs : List G) : G → Prop where
  | unit : Span xs 𝟙
  | gen {x} : x ∈ xs → Span xs x
  | mult {x y} : Span xs x → Span xs y → Span xs (x ⋆ y)
  | inv {x} : Span xs x → Span xs (ι x)

private theorem Span.lift {xs ys : List G} (h : ∀ x ∈ xs, Span ys x) {z} :
    Span xs z → Span ys z := by
  intro hz
  induction hz with
  | unit => exact .unit
  | gen member => exact h _ member
  | mult _ _ ih jh => exact .mult ih jh
  | inv _ ih => exact .inv ih

private theorem Span.conjugate {xs ys : List G} (a : G)
    (h : ∀ x ∈ xs, Span ys (conj a x)) {z} : Span xs z → Span ys (conj a z) := by
  intro hz
  induction hz with
  | unit => simpa [conj] using (Span.unit : Span ys 𝟙)
  | gen member => exact h _ member
  | mult _ _ ih jh => rw [conj_mul]; exact .mult ih jh
  | inv _ ih => rw [conj_inv]; exact .inv ih

/-- Incoming edges record a predecessor vertex and a conjugating group element. -/
structure Graph (V G : Type) where
  seed : V → List G
  incoming : V → List (V × G)

def Graph.terms (F : Graph V G) : Nat → V → List G
  | 0, v => F.seed v
  | n + 1, v => F.terms n v ++ (F.incoming v).flatMap fun e =>
      (F.terms n e.1).map (conj e.2)

abbrev Stage (F : Graph V G) (n : Nat) (v : V) (x : G) := Span (F.terms n v) x
def Limit (F : Graph V G) (v : V) (x : G) := ∃ n, Stage F n v x

def FinitelyGenerated (K : G → Prop) := ∃ xs : List G, ∀ x, K x ↔ Span xs x

private theorem step_up (F : Graph V G) {n v x} : Stage F n v x → Stage F (n+1) v x :=
  Span.lift fun _ h => .gen (List.mem_append_left _ h)

private theorem advance (F : Graph V G) {v u : V} {a x : G} {n : Nat}
    (edge : (u,a) ∈ F.incoming v) : Stage F n u x → Stage F (n+1) v (conj a x) := by
  apply Span.conjugate
  intro z hz
  apply Span.gen
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u,a), edge, List.mem_map.mpr ⟨z, hz, rfl⟩⟩)

private theorem zero_up (F : Graph V G) {v x} (h : Stage F 0 v x) (n : Nat) : Stage F n v x := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_up F ih

/-- If every vertex stalls simultaneously, all following stages are generated already. -/
theorem simultaneous_stability (F : Graph V G) (n : Nat)
    (fixed : ∀ v x, Stage F (n+1) v x → Stage F n v x) :
    ∀ m v x, Stage F m v x → Stage F n v x := by
  intro m
  induction m with
  | zero => exact fun _ _ h => zero_up F h n
  | succ m ih =>
    intro v x
    apply Span.lift
    intro z hz
    rcases List.mem_append.mp hz with old | fresh
    · exact ih _ _ (.gen old)
    · obtain ⟨⟨u,a⟩, edge, hz⟩ := List.mem_flatMap.mp fresh
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact fixed _ _ (advance F edge (ih _ _ (.gen hy)))

theorem fresh_at_every_stage (F : Graph V G) (target : V)
    (infiniteGeneration : ¬ FinitelyGenerated (Limit F target)) (n : Nat) :
    ∃ v x, x ∈ F.terms (n+1) v ∧ ¬ Stage F n v x := by
  classical
  apply Classical.byContradiction
  intro absent
  have fixed (v : V) (x : G) : Stage F (n+1) v x → Stage F n v x := by
    apply Span.lift
    intro z hz
    exact Classical.byContradiction fun neg => absent ⟨v, z, hz, neg⟩
  apply infiniteGeneration
  refine ⟨F.terms n target, fun x => ⟨?_, fun h => ⟨n, h⟩⟩⟩
  rintro ⟨m, hm⟩
  exact simultaneous_stability F n fixed m target x hm

/-- A seed transported through at most n edges has linearly bounded length. -/
theorem term_length (F : Graph V G) (w : WordLength G) (E : Nat)
    (seeds : ∀ v x, x ∈ F.seed v → w.len x ≤ E)
    (edges : ∀ v u a, (u,a) ∈ F.incoming v → w.len a ≤ E) :
    ∀ n v x, x ∈ F.terms n v → w.len x ≤ (2*n+1)*E := by
  intro n
  induction n with
  | zero => simpa [Graph.terms] using seeds
  | succ n ih =>
    intro v x hx
    rcases List.mem_append.mp hx with old | fresh
    · have prev := ih v x old
      have more := Nat.mul_le_mul_right E (show 2*n+1 ≤ 2*(n+1)+1 by omega)
      exact Nat.le_trans prev more
    · obtain ⟨⟨u,a⟩, edge, hx⟩ := List.mem_flatMap.mp fresh
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have h := w.conjugate a y
      have h' := ih u y hy
      have bound := edges v u a edge
      have eq : 2*(n+1)+1 = (2*n+1)+2 := by omega
      change w.len (conj a y) ≤ _
      rw [eq, Nat.add_mul]
      omega

/-- The accumulated conjugator on a directed path. -/
inductive Walk (F : Graph V G) (s : V) : V → G → Prop where
  | refl : Walk F s s 𝟙
  | next {u v : V} {b a : G} : Walk F s u b → (u,a) ∈ F.incoming v →
      Walk F s v (a ⋆ b)

def Reaches (F : Graph V G) (s t : V) := ∃ a, Walk F s t a

private theorem Walk.prepend {F : Graph V G} {u v t : V} {a b : G}
    (edge : (u,a) ∈ F.incoming v) (walk : Walk F v t b) : Walk F u t (b ⋆ a) := by
  induction walk with
  | refl => simpa using (Walk.next (Walk.refl : Walk F u u 𝟙) edge)
  | next _ nextEdge ih => simpa [GroupLaw.assoc] using Walk.next ih nextEdge

private theorem Walk.transport {F : Graph V G} {u v : V} {a x : G}
    (walk : Walk F u v a) (member : Limit F u x) : Limit F v (conj a x) := by
  induction walk with
  | refl => simpa [conj, ← inv_unique (GroupLaw.one_mul (𝟙 : G))] using member
  | next _ edge ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n+1, by rw [← conj_comp]; exact advance F edge h⟩

private theorem growing_predecessor (F : Graph V G) (target : V)
    (nf : ¬ FinitelyGenerated (Limit F target)) (n : Nat) :
    ∃ v x, Reaches F v target ∧ x ∈ F.terms (n+1) v ∧ ¬ Stage F n v x := by
  classical
  apply Classical.byContradiction
  intro absent
  have stable (v : V) (rel : Reaches F v target) (x : G) :
      Stage F (n+1) v x → Stage F n v x := by
    apply Span.lift
    intro z hz
    exact Classical.byContradiction fun h => absent ⟨v, z, rel, hz, h⟩
  have allStages : ∀ m v, Reaches F v target → ∀ x, Stage F m v x → Stage F n v x := by
    intro m
    induction m with
    | zero => exact fun _ _ _ h => zero_up F h n
    | succ m ih =>
      intro v rel x
      apply Span.lift
      intro z hz
      rcases List.mem_append.mp hz with old | added
      · exact ih v rel _ (.gen old)
      · obtain ⟨⟨u,a⟩, edge, hz⟩ := List.mem_flatMap.mp added
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        have upstream : Reaches F u target := by
          obtain ⟨b, path⟩ := rel
          exact ⟨b ⋆ a, path.prepend edge⟩
        exact stable _ rel _ (advance F edge (ih u upstream _ (.gen hy)))
  apply nf
  refine ⟨F.terms n target, fun x => ⟨?_, fun h => ⟨n, h⟩⟩⟩
  rintro ⟨m, hm⟩
  exact allStages m target ⟨_, .refl⟩ x hm

private theorem nodup_map_inj {A B : Type} {xs : List A} (f : A → B)
    (inj : ∀ a b, f a = f b → a = b) (h : xs.Nodup) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun ne eq => ne (inj _ _ eq))

private theorem distinct_double {xs ys : List G} {a : G}
    (distinct : xs.Nodup) (old : ∀ x ∈ xs, Span ys x) (fresh : ¬Span ys a) :
    (xs ++ xs.map (fun x => x ⋆ a)).Nodup := by
  refine List.nodup_append.mpr ⟨distinct, nodup_map_inj _ ?_ distinct, ?_⟩
  · intro x y eq
    have h := congrArg (fun z => z ⋆ ι a) eq
    simpa [GroupLaw.assoc] using h
  · intro x hx z hz eq
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    have member : Span ys (ι y ⋆ x) := .mult (.inv (old y hy)) (old x hx)
    rw [eq, inv_left] at member
    exact fresh member

def hits [DecidableEq V] (tag : Nat → V) : Nat → V → Nat
  | 0, _ => 0
  | n+1, v => hits tag n v + (if tag n = v then 1 else 0)

private theorem sum_mono (keys : List V) (f g : V → Nat)
    (h : ∀ v ∈ keys, f v ≤ g v) : (keys.map f).sum ≤ (keys.map g).sum := by
  induction keys with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem hits_sum [DecidableEq V] (keys : List V) (tag : Nat → V)
    (covers : ∀ n, tag n ∈ keys) : ∀ n, n ≤ (keys.map (hits tag n)).sum := by
  have adds (n : Nat) : ∀ ks : List V, tag n ∈ ks →
      (ks.map (hits tag n)).sum + 1 ≤ (ks.map (hits tag (n+1))).sum := by
    intro ks
    induction ks with
    | nil => simp
    | cons v vs ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      by_cases eq : tag n = v
      · have rest := sum_mono vs (hits tag n) (hits tag (n+1)) (by
          intro x _; simp only [hits]; omega)
        simp [hits, eq] at rest ⊢
        omega
      · have rest := ih ((List.mem_cons.mp h).resolve_left eq)
        simp [hits, eq] at rest ⊢
        omega
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (adds n keys (covers n))

private theorem frequent [DecidableEq V] (keys : List V) (tag : Nat → V)
    (covers : ∀ n, tag n ∈ keys) (k : Nat) :
    ∃ v ∈ keys, k < hits tag (k * keys.length + 1) v := by
  classical
  let n := k * keys.length + 1
  apply Classical.byContradiction
  intro absent
  have upper := sum_mono keys (hits tag n) (fun _ => k) (by
    intro v hv; exact Nat.le_of_not_gt (fun gt => absent ⟨v,hv,gt⟩))
  have countConstant (ks : List V) : (ks.map (fun _ => k)).sum = k * ks.length := by
    induction ks with
    | nil => simp
    | cons v vs ih => simp [ih, Nat.mul_succ, Nat.add_comm]
  rw [countConstant] at upper
  have lower := hits_sum keys tag covers n
  dsimp [n] at upper lower
  omega

private theorem stage_products [DecidableEq V] (F : Graph V G) (w : WordLength G)
    (tag : Nat → V) (value : Nat → G) (N M : Nat)
    (good : ∀ n, value n ∈ F.terms (n+1) (tag n) ∧ ¬Stage F n (tag n) (value n))
    (small : ∀ n < N, w.len (value n) ≤ M) (v : V) :
    ∀ n ≤ N, ∃ xs : List G, xs.Nodup ∧ xs.length = 2 ^ hits tag n v ∧
      ∀ x ∈ xs, Stage F n v x ∧ w.len x ≤ n*M := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[𝟙], by simp, by simp [hits], fun x hx => by
      have eq : x = 𝟙 := by simpa using hx
      subst x
      exact ⟨.unit, by simp [w.unit]⟩⟩
  | succ n ih =>
    intro leN
    obtain ⟨xs, distinct, size, support⟩ := ih (by omega)
    by_cases eq : tag n = v
    · subst v
      have h := good n
      refine ⟨xs ++ xs.map (fun x => x ⋆ value n),
        distinct_double distinct (fun x hx => (support x hx).1) h.2, ?_, ?_⟩
      · simp [hits, size, Nat.pow_succ, Nat.mul_two]
      · intro x hx
        rcases List.mem_append.mp hx with old | added
        · obtain ⟨membership, length⟩ := support x old
          exact ⟨step_up F membership, by rw [Nat.succ_mul]; omega⟩
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp added
          obtain ⟨membership, length⟩ := support y hy
          exact ⟨.mult (step_up F membership) (.gen h.1), by
            rw [Nat.succ_mul]
            exact Nat.le_trans (w.mult _ _) (Nat.add_le_add length (small n (by omega)))⟩
    · refine ⟨xs, distinct, by simpa [hits, eq] using size, ?_⟩
      intro x hx
      obtain ⟨membership, length⟩ := support x hx
      exact ⟨step_up F membership, by rw [Nat.succ_mul]; omega⟩

private theorem member_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst x; simp
    · have lower := ih mem; simp only [List.sum_cons]; omega

private theorem finite_bounds (F : Graph V G) (w : WordLength G)
    (keys : List V) (covers : ∀ v, v ∈ keys) :
    ∃ E, (∀ v x, x ∈ F.seed v → w.len x ≤ E) ∧
      (∀ v u a, (u,a) ∈ F.incoming v → w.len a ≤ E) := by
  let cost (v : V) := ((F.seed v).map w.len).sum +
    ((F.incoming v).map (fun p => w.len p.2)).sum
  refine ⟨(keys.map cost).sum, ?_, ?_⟩
  · intro v x hx
    have vert : cost v ≤ (keys.map cost).sum :=
      member_le_sum (List.mem_map.mpr ⟨v, covers v, rfl⟩)
    have elem : w.len x ≤ ((F.seed v).map w.len).sum :=
      member_le_sum (List.mem_map.mpr ⟨x, hx, rfl⟩)
    dsimp [cost] at vert ⊢
    omega
  · intro v u a ha
    have vert : cost v ≤ (keys.map cost).sum :=
      member_le_sum (List.mem_map.mpr ⟨v, covers v, rfl⟩)
    have elem : w.len a ≤ ((F.incoming v).map (fun p => w.len p.2)).sum :=
      member_le_sum (List.mem_map.mpr ⟨(u,a), ha, rfl⟩)
    dsimp [cost] at vert ⊢
    omega

private theorem square_bound (m E Q k : Nat) :
    let N := k*m+1
    N * ((2*N+1)*E) + 2*Q ≤
      (k+1)^2 * ((m+1)*(3*(m+1)*E)+2*Q+1) := by
  dsimp only
  let A := (k+1)*(m+1)
  have posA : 0 < A := Nat.mul_pos (by omega) (by omega)
  have Nbound : k*m+1 ≤ A := by dsimp [A]; rw [Nat.succ_mul, Nat.mul_succ]; omega
  have edgeBound : 2*(k*m+1)+1 ≤ 3*A := by omega
  have main := Nat.mul_le_mul Nbound (Nat.mul_le_mul_right E edgeBound)
  have regroup : A * ((3*A)*E) = (k+1)^2 * ((m+1)*(3*(m+1)*E)) := by
    simp only [A, Nat.pow_two]
    ac_rfl
  rw [regroup] at main
  have central := Nat.le_mul_of_pos_left (2*Q) (Nat.pow_pos (n := 2) (show 0 < k+1 by omega))
  calc
    _ ≤ (k+1)^2 * ((m+1)*(3*(m+1)*E)) + (k+1)^2*(2*Q) := Nat.add_le_add main central
    _ = (k+1)^2 * ((m+1)*(3*(m+1)*E)+2*Q) := (Nat.mul_add _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- For every k, the target contains at least 2^k elements within a uniformly
quadratic radius. The graph may have vertices that do not reach the target. -/
theorem quadratic_witnesses (F : Graph V G) (w : WordLength G)
    (keys : List V) (covers : ∀ v, v ∈ keys) (target : V)
    (notFinite : ¬FinitelyGenerated (Limit F target)) :
    ∃ C > 0, ∀ k, ∃ xs : List G, xs.Nodup ∧ 2^k ≤ xs.length ∧
      ∀ x ∈ xs, Limit F target x ∧ w.len x ≤ (k+1)^2*C := by
  classical
  obtain ⟨E, seedBound, edgeBound⟩ := finite_bounds F w keys covers
  let fresh := growing_predecessor F target notFinite
  let tag (n : Nat) := (fresh n).choose
  let value (n : Nat) := (fresh n).choose_spec.choose
  have certified (n : Nat) : Reaches F (tag n) target ∧
      value n ∈ F.terms (n+1) (tag n) ∧ ¬Stage F n (tag n) (value n) :=
    (fresh n).choose_spec.choose_spec
  let lift (v : V) := if h : Reaches F v target then h.choose else (𝟙 : G)
  have path (v : V) (h : Reaches F v target) : Walk F v target (lift v) := by
    simpa [lift, h] using h.choose_spec
  let Q := (keys.map (fun v => w.len (lift v))).sum
  let C := (keys.length+1)*(3*(keys.length+1)*E)+2*Q+1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro k
  let N := k*keys.length+1
  let M := (2*N+1)*E
  obtain ⟨v, hv, freq⟩ := frequent keys tag (fun n => covers (tag n)) k
  have rel : Reaches F v target := by
    apply Classical.byContradiction
    intro none
    have absent (n : Nat) : tag n ≠ v := fun eq => none (eq ▸ (certified n).1)
    have zero : ∀ n, hits tag n v = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [hits, absent n, ih]
    rw [zero] at freq
    omega
  have limited (n : Nat) (small : n < N) : w.len (value n) ≤ M := by
    have len := term_length F w E seedBound edgeBound (n+1) (tag n) (value n) (certified n).2.1
    exact Nat.le_trans len (Nat.mul_le_mul_right E (show 2*(n+1)+1 ≤ 2*N+1 by omega))
  obtain ⟨xs, distinct, size, inside⟩ :=
    stage_products F w tag value N M (fun n => (certified n).2) limited v N (Nat.le_refl N)
  refine ⟨xs.map (conj (lift v)), nodup_map_inj _ (fun _ _ => conj_injective _) distinct, ?_, ?_⟩
  · rw [List.length_map, size]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt freq)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨member, len⟩ := inside y hy
    refine ⟨(path v rel).transport ⟨N, member⟩, ?_⟩
    have liftBound : w.len (lift v) ≤ Q :=
      member_le_sum (List.mem_map.mpr ⟨v, hv, rfl⟩)
    have initial := w.conjugate (lift v) y
    apply Nat.le_trans _ (square_bound keys.length E Q k)
    change w.len (conj (lift v) y) ≤ N*M+2*Q
    omega

/-- Integer formulation at every sufficiently large radius, not just a sequence:
the lower bound is 2 raised to the integer square root of R/C minus one. -/
theorem growth_at_all_radii (F : Graph V G) (w : WordLength G)
    (keys : List V) (covers : ∀ v, v ∈ keys) (target : V)
    (notFinite : ¬FinitelyGenerated (Limit F target)) :
    ∃ C > 0, ∀ R ≥ C, ∃ xs : List G, xs.Nodup ∧
      2 ^ (Nat.sqrt (R / C) - 1) ≤ xs.length ∧
      ∀ x ∈ xs, Limit F target x ∧ w.len x ≤ R := by
  obtain ⟨C, pos, many⟩ := quadratic_witnesses F w keys covers target notFinite
  refine ⟨C, pos, ?_⟩
  intro R large
  let s := Nat.sqrt (R/C)
  have positiveS : 0 < s := by
    have p := Nat.div_pos large pos
    have limit := Nat.lt_succ_sqrt (R/C)
    by_cases eq : s = 0
    · change R/C < (s+1)*(s+1) at limit
      simp [eq] at limit
      omega
    · omega
  obtain ⟨xs, distinct, count, inside⟩ := many (s-1)
  refine ⟨xs, distinct, count, ?_⟩
  intro x hx
  obtain ⟨member, len⟩ := inside x hx
  refine ⟨member, Nat.le_trans len ?_⟩
  rw [show s-1+1=s by omega, Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right C (Nat.sqrt_le (R/C))) (Nat.div_mul_le_self R C)

/-- A path seed includes paths of length zero. -/
def PathSeed (F : Graph V G) (v : V) (x : G) : Prop :=
  ∃ u a z, z ∈ F.seed u ∧ Walk F u v a ∧ x = conj a z

structure SubgroupPredicate (P : G → Prop) : Prop where
  unit : P 𝟙
  mult : ∀ {x y}, P x → P y → P (x ⋆ y)
  inverse : ∀ {x}, P x → P (ι x)

private theorem stages_mono (F : Graph V G) {n m : Nat} {v x}
    (le : n ≤ m) (old : Stage F n v x) : Stage F m v x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact old
  | succ d ih => exact step_up F (ih (by omega))

theorem limit_subgroup (F : Graph V G) (v : V) : SubgroupPredicate (Limit F v) := by
  refine ⟨⟨0, .unit⟩, ?_, ?_⟩
  · rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨max n m, .mult (stages_mono F (Nat.le_max_left n m) hx)
        (stages_mono F (Nat.le_max_right n m) hy)⟩
  · rintro x ⟨n, hx⟩
    exact ⟨n, .inv hx⟩

private theorem term_is_path_seed (F : Graph V G) :
    ∀ n v x, x ∈ F.terms n v → PathSeed F v x := by
  intro n
  induction n with
  | zero =>
    intro v x h
    exact ⟨v, 𝟙, x, h, .refl, by simp [conj, ← inv_unique (GroupLaw.one_mul (𝟙 : G))]⟩
  | succ n ih =>
    intro v x h
    rcases List.mem_append.mp h with old | add
    · exact ih _ _ old
    · obtain ⟨⟨u,a⟩, edge, hx⟩ := List.mem_flatMap.mp add
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      obtain ⟨s,b,y,hy,path,rfl⟩ := ih u z hz
      exact ⟨s, a ⋆ b, y, hy, .next path edge, conj_comp _ _ _⟩

/-- The stage union is exactly the subgroup algebraically generated by all
finite-path conjugates of seeds, expressed by its universal property. -/
theorem limit_iff_generated_paths (F : Graph V G) (v : V) (x : G) :
    Limit F v x ↔ ∀ P : G → Prop, SubgroupPredicate P →
      (∀ z, PathSeed F v z → P z) → P x := by
  constructor
  · rintro ⟨n, member⟩ P closed hp
    induction member with
    | unit => exact closed.unit
    | gen h => exact hp _ (term_is_path_seed F n v _ h)
    | mult _ _ ih jh => exact closed.mult ih jh
    | inv _ ih => exact closed.inverse ih
  · intro generated
    apply generated _ (limit_subgroup F v)
    rintro _ ⟨u,a,z,seed,walk,rfl⟩
    exact walk.transport ⟨0, .gen seed⟩

/-- A length n is realized by a word on the specified alphabet. -/
def Represents (alphabet : List G) (x : G) (n : Nat) : Prop :=
  ∃ word : List G, (∀ a ∈ word, a ∈ alphabet) ∧ wordProduct word = x ∧ word.length = n

private theorem least_witness {P : Nat → Prop} (some : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n, pn⟩ := some
  have descend : ∀ t, P t → ∃ r, P r ∧ ∀ m, P m → r ≤ m := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro pt
      by_cases lower : ∃ j < t, P j
      · obtain ⟨j, lt, pj⟩ := lower
        exact ih j lt pj
      · exact ⟨t, pt, fun m pm => Nat.le_of_not_gt (fun lt => lower ⟨m,lt,pm⟩)⟩
  exact descend n pn

private theorem read_append (us vs : List G) : wordProduct (us ++ vs) = wordProduct us ⋆ wordProduct vs := by
  induction us with
  | nil => simp [wordProduct]
  | cons x xs ih => simp [wordProduct, ih, GroupLaw.assoc]

private theorem rep_product {A : List G} {x y : G} {m n : Nat}
    (hx : Represents A x m) (hy : Represents A y n) : Represents A (x ⋆ y) (m+n) := by
  obtain ⟨u, hu, rfl, rfl⟩ := hx
  obtain ⟨v, hv, rfl, rfl⟩ := hy
  refine ⟨u ++ v, ?_, read_append _ _, List.length_append⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

private theorem rep_inverse {A : List G} (symmetric : ∀ a ∈ A, ι a ∈ A) {x : G} {m : Nat}
    (hx : Represents A x m) : Represents A (ι x) m := by
  obtain ⟨u, hu, rfl, rfl⟩ := hx
  refine ⟨u.reverse.map GroupLaw.inv, ?_, inverse_reading _, by simp⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact symmetric _ (hu _ (by simpa using hb))

/-- The actual shortest word length for a finite symmetric generating alphabet. -/
noncomputable def WordLength.ofAlphabet (A : List G) (symmetric : ∀ a ∈ A, ι a ∈ A)
    (generates : ∀ x, ∃ n, Represents A x n) : WordLength G := by
  let best (x : G) := least_witness (generates x)
  let len (x : G) := (best x).choose
  have spec (x : G) : Represents A x (len x) ∧ ∀ m, Represents A x m → len x ≤ m :=
    (best x).choose_spec
  have rev (x : G) : len (ι x) ≤ len x := (spec _).2 _ (rep_inverse symmetric (spec x).1)
  exact {
    len := len
    unit := Nat.eq_zero_of_le_zero ((spec _).2 0 ⟨[], by simp, rfl, rfl⟩)
    mult := fun a b => (spec _).2 _ (rep_product (spec a).1 (spec b).1)
    inverse := fun a => Nat.le_antisymm (rev a) (by simpa [inv_invol] using rev (ι a))
  }

theorem WordLength.ofAlphabet_shortest (A : List G) (symmetric : ∀ a ∈ A, ι a ∈ A)
    (generates : ∀ x, ∃ n, Represents A x n) (x : G) :
    let length := (WordLength.ofAlphabet A symmetric generates).len x
    Represents A x length ∧ ∀ m, Represents A x m → length ≤ m :=
  (least_witness (generates x)).choose_spec

/-- This is the subgroup generated by the conjugated seeds, independently of the stages. -/
def PathGroup (F : Graph V G) (v : V) (x : G) : Prop :=
  ∀ P : G → Prop, SubgroupPredicate P → (∀ z, PathSeed F v z → P z) → P x

/-- The group-theoretic theorem with the standard finite-alphabet word metric. -/
theorem finite_graph_word_growth (F : Graph V G) (vertices : List V)
    (covers : ∀ v, v ∈ vertices) (A : List G) (symmetric : ∀ a ∈ A, ι a ∈ A)
    (generates : ∀ x, ∃ n, Represents A x n) (target : V)
    (notFinite : ¬FinitelyGenerated (PathGroup F target)) :
    ∃ C > 0, ∀ R ≥ C, ∃ xs : List G, xs.Nodup ∧
      2 ^ (Nat.sqrt (R / C) - 1) ≤ xs.length ∧
      ∀ x ∈ xs, PathGroup F target x ∧ (WordLength.ofAlphabet A symmetric generates).len x ≤ R := by
  have eq : PathGroup F target = Limit F target :=
    funext fun x => propext (limit_iff_generated_paths F target x).symm
  rw [eq] at notFinite ⊢
  exact growth_at_all_radii F (WordLength.ofAlphabet A symmetric generates) vertices covers target notFinite

theorem PathGroup.closed (F : Graph V G) (v : V) : SubgroupPredicate (PathGroup F v) := by
  have eq : PathGroup F v = Limit F v := funext fun x => propext (limit_iff_generated_paths F v x).symm
  rw [eq]
  exact limit_subgroup F v

theorem PathGroup.seed (F : Graph V G) {v x} (hx : x ∈ F.seed v) : PathGroup F v x :=
  (limit_iff_generated_paths F v x).mp ⟨0, .gen hx⟩

theorem PathGroup.edge (F : Graph V G) {u v a x} (edge : (u,a) ∈ F.incoming v)
    (h : PathGroup F u x) : PathGroup F v (conj a x) := by
  obtain ⟨n, hn⟩ := (limit_iff_generated_paths F u x).mpr h
  exact (limit_iff_generated_paths F v _).mp ⟨n+1, advance F edge hn⟩

theorem PathGroup.least (F : Graph V G) (P : V → G → Prop)
    (groups : ∀ v, SubgroupPredicate (P v)) (seeds : ∀ v x, x ∈ F.seed v → P v x)
    (edges : ∀ v u a, (u,a) ∈ F.incoming v → ∀ x, P u x → P v (conj a x)) :
    ∀ v x, PathGroup F v x → P v x := by
  intro v x h
  apply h (P v) (groups v)
  clear h
  rintro _ ⟨u,a,z,hz,walk,rfl⟩
  induction walk with
  | refl => simpa [conj, ← inv_unique (GroupLaw.one_mul (𝟙 : G))] using seeds u z hz
  | next _ edge ih => rw [← conj_comp]; exact edges _ _ _ edge _ ih

end MullerSchupp.PathGrowth
