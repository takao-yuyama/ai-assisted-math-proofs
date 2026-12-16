import WellNestedWordProblem.AnnulusSplitting.CoverGraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-! Triangulated mapping cylinders attach private polygonal disks along
closed walks, even when an attaching walk repeats vertices or edges. -/

namespace WellNestedWordProblem.AnnulusSplitting.Presentation

open SimpleGraph WNExternal.OpenAI.Polyhedron

variable {V R G : Type} [DecidableEq V]
variable {K : AbstractSimplicialComplex V}

/-- Each step of the walk corresponds to a separate side of the attaching polygon. -/
structure AttachingWalk (K : AbstractSimplicialComplex V) where
  start : V
  path : (baseGraph K).Walk start start
  three_le : 3 ≤ path.length

namespace AttachingWalk

def first (a : AttachingWalk K) : Fin a.path.length :=
  ⟨0, by have := a.three_le; omega⟩

def next (a : AttachingWalk K) (i : Fin a.path.length) : Fin a.path.length :=
  if h : i.val + 1 < a.path.length then ⟨i.val + 1, h⟩ else a.first

def baseVertex (a : AttachingWalk K) (i : Fin a.path.length) : V :=
  a.path.getVert i

theorem baseVertex_next (a : AttachingWalk K) (i : Fin a.path.length) :
    a.baseVertex (a.next i) = a.path.getVert (i.val + 1) := by
  unfold next
  split
  · rfl
  · rename_i h
    have last : i.val + 1 = a.path.length := by have := i.isLt; omega
    rw [last, Walk.getVert_length]
    exact a.path.getVert_zero

theorem base_adj (a : AttachingWalk K) (i : Fin a.path.length) :
    (baseGraph K).Adj (a.baseVertex i) (a.baseVertex (a.next i)) := by
  rw [baseVertex_next]
  exact a.path.adj_getVert_succ i.isLt

theorem next_ne (a : AttachingWalk K) (i : Fin a.path.length) : a.next i ≠ i :=
  fun h => (a.base_adj i).ne (congrArg a.baseVertex h).symm

end AttachingWalk

variable (A : R → AttachingWalk K)

/-- The old vertices, the private rim vertices, and a private center for each disk. -/
abbrev Vertex := V ⊕ ((Σ r : R, Fin (A r).path.length) ⊕ R)

abbrev old (x : V) : Vertex A := .inl x

abbrev rim (r : R) (i : Fin (A r).path.length) : Vertex A := .inr (.inl ⟨r, i⟩)

abbrev center (r : R) : Vertex A := .inr (.inr r)

private def oldEmbedding : V ↪ Vertex A := ⟨old A, Sum.inl_injective⟩

/-- Two triangles per strip sector and one per cone sector. -/
inductive ListedFace [DecidableEq R] : Finset (Vertex A) → Prop
  | base {s : Finset V} (face : s ∈ K.faces) :
      ListedFace (s.map (oldEmbedding A))
  | lower (r : R) (i : Fin (A r).path.length) :
      ListedFace {rim A r i, old A ((A r).baseVertex i), old A ((A r).baseVertex ((A r).next i))}
  | upper (r : R) (i : Fin (A r).path.length) :
      ListedFace {rim A r i, rim A r ((A r).next i), old A ((A r).baseVertex ((A r).next i))}
  | cap (r : R) (i : Fin (A r).path.length) :
      ListedFace {center A r, rim A r i, rim A r ((A r).next i)}

variable [DecidableEq R]

/-- Keep the old complex and attach one triangulated disk, with a mapping
cylinder along its rim, for each indexed walk. -/
def complex : AbstractSimplicialComplex (Vertex A) where
  faces := {s | s.Nonempty ∧ ∃ t, ListedFace A t ∧ s ⊆ t}
  isRelLowerSet_faces := by
    rintro s ⟨nonempty, t, listed, sub⟩
    exact ⟨nonempty, fun _ hst ht => ⟨ht, t, listed, hst.trans sub⟩⟩
  singleton_mem x := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    rcases x with x | (⟨r, i⟩ | r)
    · exact ⟨_, .base (K.singleton_mem x), by simp [oldEmbedding]⟩
    · exact ⟨_, .lower r i, by simp⟩
    · exact ⟨_, .cap r (A r).first, by simp⟩

private theorem face_of_listed {s t : Finset (Vertex A)} (ht : ListedFace A t)
    (nonempty : s.Nonempty) (sub : s ⊆ t) : s ∈ (complex A).faces :=
  ⟨nonempty, t, ht, sub⟩

private lemma pair_subset {X : Type} [DecidableEq X] {s : Finset X} {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : {x,y} ⊆ s := by
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma triple_subset {X : Type} [DecidableEq X] {s : Finset X} {x y z : X}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) : {x,y,z} ⊆ s := by
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> assumption

private theorem lower_face (r : R) (i : Fin (A r).path.length) :
    {rim A r i, old A ((A r).baseVertex i), old A ((A r).baseVertex ((A r).next i))}
      ∈ (complex A).faces :=
  face_of_listed A (.lower r i) (by simp) (fun _ h => h)

private theorem upper_face (r : R) (i : Fin (A r).path.length) :
    {rim A r i, rim A r ((A r).next i), old A ((A r).baseVertex ((A r).next i))}
      ∈ (complex A).faces :=
  face_of_listed A (.upper r i) (by simp) (fun _ h => h)

private theorem cap_face (r : R) (i : Fin (A r).path.length) :
    {center A r, rim A r i, rim A r ((A r).next i)} ∈ (complex A).faces :=
  face_of_listed A (.cap r i) (by simp) (fun _ h => h)

theorem face_card_le_three (oldDim : ∀ s ∈ K.faces, s.card ≤ 3)
    {s : Finset (Vertex A)} (face : s ∈ (complex A).faces) : s.card ≤ 3 := by
  obtain ⟨_, t, ht, sub⟩ := face
  apply (Finset.card_le_card sub).trans
  cases ht with
  | base h => simpa using oldDim _ h
  | lower r i | upper r i | cap r i =>
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

def oldGraphHom : baseGraph K →g baseGraph (complex A) where
  toFun := old A
  map_rel' {x y} h := by
    refine ⟨fun eq => h.ne (Sum.inl_injective eq), ?_⟩
    exact face_of_listed A (.base h.2) (by simp)
      (by simp [oldEmbedding])

theorem rim_adj_old (r : R) (i : Fin (A r).path.length) :
    (baseGraph (complex A)).Adj (rim A r i) (old A ((A r).baseVertex i)) :=
  ⟨by simp, face_of_listed A (.lower r i) (by simp) (pair_subset (by simp) (by simp))⟩

theorem center_adj_rim (r : R) (i : Fin (A r).path.length) :
    (baseGraph (complex A)).Adj (center A r) (rim A r i) :=
  ⟨by simp, face_of_listed A (.cap r i) (by simp) (pair_subset (by simp) (by simp))⟩

theorem preconnected (connected : (baseGraph K).Preconnected) :
    (baseGraph (complex A)).Preconnected := by
  have attaches (x : Vertex A) :
      ∃ a : V, (baseGraph (complex A)).Reachable (old A a) x := by
    rcases x with x | (⟨r, i⟩ | r)
    · exact ⟨x, ⟨Walk.nil⟩⟩
    · exact ⟨_, (rim_adj_old A r i).symm.reachable⟩
    · let i := (A r).first
      exact ⟨_, (rim_adj_old A r i).symm.reachable.trans (center_adj_rim A r i).symm.reachable⟩
  intro x y
  obtain ⟨a, ax⟩ := attaches x
  obtain ⟨b, by'⟩ := attaches y
  obtain ⟨p⟩ := connected a b
  exact ax.symm.trans ((show (baseGraph (complex A)).Reachable (old A a) (old A b) from
    ⟨p.map (oldGraphHom A)⟩).trans by')

section Labels

variable [Group G]

@[simp] theorem walkValue_nil (v : Voltage K G) (x : V) :
    walkValue v (Walk.nil : (baseGraph K).Walk x x) = 1 := rfl

@[simp] theorem walkValue_cons (v : Voltage K G) {x y z : V}
    (e : (baseGraph K).Adj x y) (p : (baseGraph K).Walk y z) :
    walkValue v (p.cons e) = v.value x y * walkValue v p := rfl

theorem walkValue_append (v : Voltage K G) {x y z : V}
    (p : (baseGraph K).Walk x y) (q : (baseGraph K).Walk y z) :
    walkValue v (p.append q) = walkValue v p * walkValue v q := by
  rw [walkValue, Walk.darts_append, List.map_append, List.prod_append]
  rfl

private lemma walkValue_take_succ (v : Voltage K G) {x y : V}
    (p : (baseGraph K).Walk x y) {i : ℕ} (hi : i < p.length) :
    walkValue v (p.take i) * v.value (p.getVert i) (p.getVert (i + 1)) =
      walkValue v (p.take (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons x z y e p ih =>
    cases i with
    | zero => rw [Walk.take_zero]; simp [Walk.take, Walk.getVert, walkValue]
    | succ i =>
      change (v.value x z * walkValue v (p.take i)) *
        v.value (p.getVert i) (p.getVert (i + 1)) = v.value x z * walkValue v (p.take (i + 1))
      rw [mul_assoc, ih (by simpa using hi)]

private lemma walkValue_take_of_le (v : Voltage K G) {x y : V}
    (p : (baseGraph K).Walk x y) {i : ℕ} (hi : p.length ≤ i) :
    walkValue v (p.take i) = walkValue v p := by
  induction p generalizing i with
  | nil => rfl
  | @cons x z y e p ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      change v.value x z * walkValue v (p.take i) = v.value x z * walkValue v p
      rw [ih (by simpa using hi)]

@[simp] private lemma walkValue_take_zero (v : Voltage K G) {x y : V}
    (p : (baseGraph K).Walk x y) : walkValue v (p.take 0) = 1 := by
  rw [Walk.take_zero]
  simp [walkValue]

private def prefixValue (v : Voltage K G) (a : AttachingWalk K) (i : Fin a.path.length) : G :=
  walkValue v (a.path.take i)

private lemma prefix_step (v : Voltage K G) (a : AttachingWalk K)
    (closes : walkValue v a.path = 1) (i : Fin a.path.length) :
    prefixValue v a i * v.value (a.baseVertex i) (a.baseVertex (a.next i)) = prefixValue v a (a.next i) := by
  rw [a.baseVertex_next]
  change walkValue v (a.path.take i) * v.value (a.path.getVert i) (a.path.getVert (i.val + 1)) =
    prefixValue v a (a.next i)
  rw [walkValue_take_succ v a.path i.isLt]
  unfold AttachingWalk.next
  split
  · rfl
  · rename_i last
    rw [walkValue_take_of_le v a.path (by omega), closes]
    simp only [prefixValue, AttachingWalk.first, walkValue_take_zero]

private def shadow : Vertex A → V
  | .inl x => x
  | .inr (.inl ⟨r, i⟩) => (A r).baseVertex i
  | .inr (.inr r) => (A r).start

private def conePotential (v : Voltage K G) : Vertex A → G
  | .inr (.inl ⟨r, i⟩) => prefixValue v (A r) i
  | _ => 1

private def attachedValue (v : Voltage K G) : Vertex A → Vertex A → G
  | .inr (.inr _), .inr (.inl ⟨r, i⟩) => prefixValue v (A r) i
  | .inr (.inl ⟨r, i⟩), .inr (.inr _) => (prefixValue v (A r) i)⁻¹
  | .inr (.inr _), _ => 1
  | _, .inr (.inr _) => 1
  | x, y => v.value (shadow A x) (shadow A y)

omit [DecidableEq R] in
private lemma attachedValue_of_noncenter (v : Voltage K G) (x y : Vertex A)
    (hx : ∀ r, x ≠ center A r) (hy : ∀ r, y ≠ center A r) :
    attachedValue A v x y = v.value (shadow A x) (shadow A y) := by
  rcases x with x | (⟨r, i⟩ | r) <;> rcases y with y | (⟨s, j⟩ | s)
  all_goals first | rfl | exact (hx r rfl).elim | exact (hy s rfl).elim

omit [DecidableEq R] in
private lemma potential_of_shadow (v : Voltage K G) (t : Finset (Vertex A))
    (hc : ∀ r, center A r ∉ t)
    {s : Finset V} (hs : s ∈ K.faces) {z : V} (hz : z ∈ s)
    (image : ∀ x ∈ t, shadow A x ∈ s) :
    ∃ P : Vertex A → G, ∀ x ∈ t, ∀ y ∈ t,
      attachedValue A v x y = (P x)⁻¹ * P y := by
  refine ⟨fun x => v.value z (shadow A x), ?_⟩
  intro x hx y hy
  rw [attachedValue_of_noncenter A v x y
    (fun r eq => hc r (eq ▸ hx)) (fun r eq => hc r (eq ▸ hy))]
  have face : {z, shadow A x, shadow A y} ∈ K.faces :=
    (K.isRelLowerSet_faces hs).2 (triple_subset hz (image x hx) (image y hy)) (by simp)
  change v.value (shadow A x) (shadow A y) =
    (v.value z (shadow A x))⁻¹ * v.value z (shadow A y)
  rw [← v.triangle _ _ _ face, inv_mul_cancel_left]

private lemma potential_of_listed (v : Voltage K G)
    (closes : ∀ r, walkValue v (A r).path = 1)
    {t : Finset (Vertex A)} (ht : ListedFace A t) :
    ∃ P : Vertex A → G, ∀ x ∈ t, ∀ y ∈ t,
      attachedValue A v x y = (P x)⁻¹ * P y := by
  cases ht with
  | @base s hs =>
    obtain ⟨z, hz⟩ := (K.isRelLowerSet_faces hs).1
    refine potential_of_shadow A v _ ?_ hs hz ?_
    · intro r hr
      obtain ⟨x, _, eq⟩ := Finset.mem_map.mp hr
      cases eq
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
      exact hx
  | lower r i | upper r i =>
    have edge := (A r).base_adj i
    refine potential_of_shadow A v _ (by simp) edge.2 (z := (A r).baseVertex i) (by simp) ?_
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [shadow]
  | cap r i =>
    refine ⟨conePotential A v, ?_⟩
    have step := prefix_step v (A r) (closes r) i
    have front : v.value ((A r).baseVertex i) ((A r).baseVertex ((A r).next i)) =
        (prefixValue v (A r) i)⁻¹ * prefixValue v (A r) ((A r).next i) := by
      rw [← step, inv_mul_cancel_left]
    have back : v.value ((A r).baseVertex ((A r).next i)) ((A r).baseVertex i) =
        (prefixValue v (A r) ((A r).next i))⁻¹ * prefixValue v (A r) i := by
      rw [v.reverse ((A r).base_adj i).2, front, mul_inv_rev, inv_inv]
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [attachedValue, shadow, conePotential, v.self, front, back]

/-- Extend a voltage across the attached disks when each attaching walk has
trivial label product. The extension agrees with the old labeling. -/
def extendVoltage (v : Voltage K G) (closes : ∀ r, walkValue v (A r).path = 1) :
    Voltage (complex A) G where
  value := attachedValue A v
  self := by
    intro x
    rcases x with x | (⟨r, i⟩ | r) <;> simp [attachedValue, shadow, v.self]
  triangle := by
    intro x y z face
    obtain ⟨_, t, ht, sub⟩ := face
    obtain ⟨P, agrees⟩ := potential_of_listed A v closes ht
    have hx := sub (show x ∈ ({x,y,z} : Finset _) by simp)
    have hy := sub (show y ∈ ({x,y,z} : Finset _) by simp)
    have hz := sub (show z ∈ ({x,y,z} : Finset _) by simp)
    rw [agrees x hx y hy, agrees y hy z hz, agrees x hx z hz, mul_assoc, mul_inv_cancel_left]

@[simp] theorem extendVoltage_old (v : Voltage K G) (closes) (x y : V) :
    (extendVoltage A v closes).value (old A x) (old A y) = v.value x y := rfl

theorem walkValue_old (W : Voltage (complex A) G) (v : Voltage K G)
    (agrees : ∀ {x y : V}, (baseGraph K).Adj x y →
      W.value (old A x) (old A y) = v.value x y)
    {x y : V} (p : (baseGraph K).Walk x y) :
    walkValue W (p.map (oldGraphHom A)) = walkValue v p := by
  induction p with
  | nil => rfl
  | cons edge p ih =>
    change W.value (old A _) (old A _) * walkValue W (p.map (oldGraphHom A)) =
      v.value _ _ * walkValue v p
    rw [agrees edge, ih]

private theorem closes_of_potential (v : Voltage K G) (a : AttachingWalk K)
    (P : Fin a.path.length → G)
    (step : ∀ i, P i * v.value (a.baseVertex i) (a.baseVertex (a.next i)) = P (a.next i)) :
    walkValue v a.path = 1 := by
  let Q (i : ℕ) := if h : i < a.path.length then P ⟨i, h⟩ else P a.first
  have step' (i : ℕ) (hi : i < a.path.length) :
      Q i * v.value (a.path.getVert i) (a.path.getVert (i + 1)) = Q (i + 1) := by
    have h := step ⟨i, hi⟩
    rw [a.baseVertex_next] at h
    simpa only [Q, dite_eq_left hi, AttachingWalk.baseVertex, AttachingWalk.next, apply_dite P] using h
  have prod (i : ℕ) (hi : i ≤ a.path.length) :
      P a.first * walkValue v (a.path.take i) = Q i := by
    induction i with
    | zero =>
      have pos : 0 < a.path.length := a.first.isLt
      simp only [walkValue_take_zero, mul_one, Q, dite_eq_left pos, AttachingWalk.first]
    | succ i ih =>
      have lt : i < a.path.length := hi
      rw [← walkValue_take_succ v a.path lt, ← mul_assoc, ih lt.le, step' i lt]
  have full := prod a.path.length le_rfl
  rw [walkValue_take_of_le v a.path le_rfl, show Q a.path.length = P a.first by simp [Q]] at full
  exact mul_left_cancel (full.trans (mul_one _).symm)

/-- Any voltage on the complex must kill the label product around every
attaching walk, even without a normalization on the new edges. -/
theorem attaching_walks_close (W : Voltage (complex A) G) (v : Voltage K G)
    (agrees : ∀ {x y : V}, (baseGraph K).Adj x y →
      W.value (old A x) (old A y) = v.value x y)
    (r : R) : walkValue v (A r).path = 1 := by
  let a := A r
  let p (i : Fin a.path.length) :=
    W.value (center A r) (rim A r i) * W.value (rim A r i) (old A (a.baseVertex i))
  apply closes_of_potential v a p
  intro i
  let u := rim A r i
  let w := rim A r (a.next i)
  let x := old A (a.baseVertex i)
  let y := old A (a.baseVertex (a.next i))
  let z := center A r
  change (W.value z u * W.value u x) *
    v.value (a.baseVertex i) (a.baseVertex (a.next i)) = W.value z w * W.value w y
  rw [← agrees (a.base_adj i), mul_assoc,
    W.triangle u x y (lower_face A r i), ← W.triangle u w y (upper_face A r i),
    ← mul_assoc, W.triangle z u w (cap_face A r i)]

theorem exists_extension_iff (v : Voltage K G) :
    (∃ W : Voltage (complex A) G, ∀ {x y : V}, (baseGraph K).Adj x y →
      W.value (old A x) (old A y) = v.value x y) ↔ ∀ r, walkValue v (A r).path = 1 := by
  constructor
  · rintro ⟨W, agrees⟩ r
    exact attaching_walks_close A W v (fun e => agrees e) r
  · intro closes
    exact ⟨extendVoltage A v closes, fun {_ _} _ => rfl⟩


/-- The connecting edges of the attached disks can be given unit values. -/
structure DiskNormalized (W : Voltage (complex A) G) : Prop where
  rim_to_old : ∀ r i, W.value (rim A r i) (old A ((A r).baseVertex i)) = 1
  center_to_first : ∀ r, W.value (center A r) (rim A r (A r).first) = 1

theorem extendVoltage_diskNormalized (v : Voltage K G) (closes : ∀ r, walkValue v (A r).path = 1) :
    DiskNormalized A (extendVoltage A v closes) where
  rim_to_old r i := v.self ((A r).baseVertex i)
  center_to_first r := walkValue_take_zero v (A r).path

private theorem agree_on_triangle (W₁ W₂ : Voltage K G) {a b c x y : V}
    (face : {a,b,c} ∈ K.faces)
    (ab : W₁.value a b = W₂.value a b) (bc : W₁.value b c = W₂.value b c)
    (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V)) :
    W₁.value x y = W₂.value x y := by
  have ac : W₁.value a c = W₂.value a c := by
    rw [← W₁.triangle _ _ _ face, ← W₂.triangle _ _ _ face, ab, bc]
  have rev {u v : V} (hu : u ∈ ({a,b,c} : Finset V)) (hv : v ∈ ({a,b,c} : Finset V))
      (h : W₁.value u v = W₂.value u v) : W₁.value v u = W₂.value v u := by
    have e := (K.isRelLowerSet_faces face).2 (pair_subset hu hv) (by simp)
    rw [W₁.reverse e, W₂.reverse e, h]
  have ba := rev (by simp) (by simp) ab
  have cb := rev (by simp) (by simp) bc
  have ca := rev (by simp) (by simp) ac
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | assumption | rw [W₁.self, W₂.self]

/-- After normalization on the connecting edges, the labels on the original
edges determine the labels on every edge of the extended complex. -/
theorem diskNormalized_agree_on_edges {W₁ W₂ : Voltage (complex A) G}
    (first : DiskNormalized A W₁) (second : DiskNormalized A W₂)
    (oldEq : ∀ {x y}, (baseGraph K).Adj x y → W₁.value (old A x) (old A y) =
      W₂.value (old A x) (old A y))
    {x y} (edge : (baseGraph (complex A)).Adj x y) : W₁.value x y = W₂.value x y := by
  have bottom (r : R) (i : Fin (A r).path.length) :
      W₁.value (rim A r i) (old A ((A r).baseVertex ((A r).next i))) =
      W₂.value (rim A r i) (old A ((A r).baseVertex ((A r).next i))) := by
    rw [← W₁.triangle _ _ _ (lower_face A r i), ← W₂.triangle _ _ _ (lower_face A r i),
      first.rim_to_old, second.rim_to_old, one_mul, one_mul, oldEq ((A r).base_adj i)]
  have top (r : R) (i : Fin (A r).path.length) :
      W₁.value (rim A r i) (rim A r ((A r).next i)) =
      W₂.value (rim A r i) (rim A r ((A r).next i)) := by
    have e₁ := W₁.triangle _ _ _ (upper_face A r i)
    have e₂ := W₂.triangle _ _ _ (upper_face A r i)
    rw [first.rim_to_old, mul_one] at e₁
    rw [second.rim_to_old, mul_one] at e₂
    exact e₁.trans ((bottom r i).trans e₂.symm)
  have radial (r : R) (i : ℕ) (hi : i < (A r).path.length) :
      W₁.value (center A r) (rim A r ⟨i, hi⟩) =
      W₂.value (center A r) (rim A r ⟨i, hi⟩) := by
    induction i with
    | zero => exact (first.center_to_first r).trans (second.center_to_first r).symm
    | succ i ih =>
      let j : Fin (A r).path.length := ⟨i, Nat.lt_of_succ_lt hi⟩
      have next : (A r).next j = ⟨i + 1, hi⟩ := by
        unfold AttachingWalk.next
        exact dite_eq_left hi
      rw [← next, ← W₁.triangle _ _ _ (cap_face A r j),
        ← W₂.triangle _ _ _ (cap_face A r j), ih j.isLt, top r j]
  obtain ⟨_, t, ht, sub⟩ := edge.2
  have hx := sub (show x ∈ ({x,y} : Finset _) by simp)
  have hy := sub (show y ∈ ({x,y} : Finset _) by simp)
  cases ht with
  | base face =>
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact oldEq ⟨fun h => edge.ne (congrArg (old A) h),
      (K.isRelLowerSet_faces face).2 (pair_subset hu hv) (by simp)⟩
  | lower r i =>
    exact agree_on_triangle W₁ W₂ (lower_face A r i)
      ((first.rim_to_old r i).trans (second.rim_to_old r i).symm)
      (oldEq ((A r).base_adj i)) hx hy
  | upper r i =>
    exact agree_on_triangle W₁ W₂ (upper_face A r i) (top r i)
      ((first.rim_to_old r ((A r).next i)).trans (second.rim_to_old r ((A r).next i)).symm) hx hy
  | cap r i =>
    exact agree_on_triangle W₁ W₂ (cap_face A r i) (radial r i.val i.isLt) (top r i) hx hy

theorem walkValue_congr {v w : Voltage K G}
    (edgeEq : ∀ {x y}, (baseGraph K).Adj x y → v.value x y = w.value x y)
    {x y : V} (p : (baseGraph K).Walk x y) : walkValue v p = walkValue w p := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [walkValue_cons, walkValue_cons, edgeEq e, ih]

variable {H : Type} [Group H]

def mapVoltage (f : G →* H) (v : Voltage K G) : Voltage K H where
  value x y := f (v.value x y)
  self x := by rw [v.self, map_one]
  triangle x y z face := by rw [← map_mul, v.triangle x y z face]

theorem walkValue_mapVoltage (f : G →* H) (v : Voltage K G)
    {x y : V} (p : (baseGraph K).Walk x y) :
    walkValue (mapVoltage f v) p = f (walkValue v p) := by
  induction p with
  | nil => exact (map_one f).symm
  | cons e p ih => rw [walkValue_cons, walkValue_cons, map_mul, ih]; rfl

end Labels

end WellNestedWordProblem.AnnulusSplitting.Presentation
