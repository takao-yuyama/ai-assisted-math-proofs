import PathGrowth

/-! Finite presentations by constant, affine unary, and affine binary operations.
A family of realizations closed under these operations admits every path seed;
the reverse inclusion may be proved by induction on the underlying derivation. -/
namespace MullerSchupp.DifferenceRecipes

open MullerSchupp.GroupComparisons MullerSchupp.PathGrowth
variable {G N : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

def Generated (X : G → Prop) (x : G) := ∀ P, SubgroupPredicate P → (∀ z, X z → P z) → P x

theorem Generated.of {X : G → Prop} {x : G} (h : X x) : Generated X x := fun _ _ contains => contains _ h

theorem Generated.closed (X : G → Prop) : SubgroupPredicate (Generated X) :=
  ⟨fun _ closed _ => closed.unit, fun a b P close incl => close.mult (a P close incl) (b P close incl),
    fun x P close incl => close.inverse (x P close incl)⟩

theorem Generated.conjugate {X Y : G → Prop} (a : G)
    (h : ∀ x, X x → Generated Y (conj a x)) {z} (mem : Generated X z) : Generated Y (conj a z) := by
  apply mem (fun g => Generated Y (conj a g)) _ h
  refine ⟨by simpa [conj] using (Generated.closed Y).unit, ?_, ?_⟩
  · intro x y hx hy; rw [conj_mul]; exact (Generated.closed Y).mult hx hy
  · intro x hx; rw [conj_inv]; exact (Generated.closed Y).inverse hx

inductive Recipe (N G : Type) where
  | atom (A : N) (d : G)
  | first (A B : N) (d c : G)
  | last (A B : N) (d c : G)
  | pair (A B C : N) (d p q : G)

namespace Recipe
variable (r : Recipe N G)
def target : N := match r with
  | .atom A _ | .first A .. | .last A .. | .pair A .. => A

def seed : G := match r with
  | .atom _ d | .first _ _ d _ | .last _ _ d _ | .pair _ _ _ d _ _ => d

def inputs : List (N × G) := match r with
  | .atom .. => []
  | .first _ B _ c | .last _ B _ c => [(B,c)]
  | .pair _ B C _ p q => [(B,p),(C,q)]

def Closed (P : N → G → Prop) : Prop := match r with
  | .atom A d => P A d
  | .first A B d c => ∀ x, P B x → P A (d ⋆ conj c x)
  | .last A B d c => ∀ x, P B x → P A (conj c x ⋆ d)
  | .pair A B C d p q => ∀ x y, P B x → P C y → P A ((d ⋆ conj p x) ⋆ conj q y)
end Recipe

def graph [DecidableEq N] (rs : List (Recipe N G)) : Graph N G where
  seed v := (rs.filter fun r => r.target = v).map Recipe.seed
  incoming v := (rs.filter fun r => r.target = v).flatMap Recipe.inputs

omit [GroupLaw G] in
private theorem mem_seed_iff [DecidableEq N] {rs : List (Recipe N G)} {v x} :
    x ∈ (graph rs).seed v ↔ ∃ r ∈ rs, r.target = v ∧ r.seed = x := by
  simp only [graph, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨hr, hv⟩,hx⟩; exact ⟨r, hr, hv, hx⟩
  · rintro ⟨r, hr, hv, hx⟩; exact ⟨r, ⟨hr,hv⟩, hx⟩

omit [GroupLaw G] in
private theorem mem_incoming_iff [DecidableEq N] {rs : List (Recipe N G)} {v u c} :
    (u,c) ∈ (graph rs).incoming v ↔ ∃ r ∈ rs, r.target = v ∧ (u,c) ∈ r.inputs := by
  simp only [graph, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨hr, hv⟩,hx⟩; exact ⟨r, hr, hv, hx⟩
  · rintro ⟨r, hr, hv, hx⟩; exact ⟨r, ⟨hr,hv⟩, hx⟩

theorem graph_closed [DecidableEq N] {rs : List (Recipe N G)} {r : Recipe N G}
    (mem : r ∈ rs) : r.Closed (PathGroup (graph rs)) := by
  have seed := PathGroup.seed (graph rs) (mem_seed_iff.mpr ⟨r, mem, rfl, rfl⟩)
  have edge (b : N) (a : G) (h : (b,a) ∈ r.inputs) {x : G} := @PathGroup.edge G N _ (graph rs) b r.target a x
    (mem_incoming_iff.mpr ⟨r, mem, rfl, h⟩)
  have closed := PathGroup.closed (graph rs) r.target
  cases r with
  | atom A d => exact seed
  | first A B d c => exact fun _ hx => closed.mult seed (edge B c (by simp [Recipe.inputs]) hx)
  | last A B d c => exact fun _ hx => closed.mult (edge B c (by simp [Recipe.inputs]) hx) seed
  | pair A B C d p q =>
    exact fun _ _ hx hy => closed.mult
      (closed.mult seed (edge B p (by simp [Recipe.inputs]) hx)) (edge C q (by simp [Recipe.inputs]) hy)

private theorem seed_mem_of_closed {P : N → G → Prop} (units : ∀ v, P v 𝟙) (r : Recipe N G)
    (holds : r.Closed P) : P r.target r.seed := by
  cases r with
  | atom => exact holds
  | first _ B _ _ => simpa [Recipe.target, Recipe.seed, conj] using holds 𝟙 (units B)
  | last _ B _ _ => simpa [Recipe.target, Recipe.seed, conj] using holds 𝟙 (units B)
  | pair _ B C _ _ _ => simpa [Recipe.target, Recipe.seed, conj] using holds 𝟙 𝟙 (units B) (units C)

private theorem conj_mem_generated_of_closed {P : N → G → Prop} (units : ∀ v, P v 𝟙) (r : Recipe N G)
    (holds : r.Closed P) {B : N} {c x : G} (edge : (B,c) ∈ r.inputs) (hx : P B x) :
    Generated (P r.target) (conj c x) := by
  have seed := Generated.of (seed_mem_of_closed units r holds)
  have closed := Generated.closed (P r.target)
  cases r with
  | atom => simp [Recipe.inputs] at edge
  | first A U d a =>
    obtain ⟨rfl,rfl⟩ : B = U ∧ c = a := by simpa [Recipe.inputs] using edge
    simpa [Recipe.seed, inv_left] using closed.mult (closed.inverse seed) (Generated.of (holds x hx))
  | last A U d a =>
    obtain ⟨rfl,rfl⟩ : B = U ∧ c = a := by simpa [Recipe.inputs] using edge
    simpa [Recipe.seed, GroupLaw.assoc] using closed.mult (Generated.of (holds x hx)) (closed.inverse seed)
  | pair A U V d a b =>
    rcases (show (B = U ∧ c = a) ∨ (B = V ∧ c = b) by simpa [Recipe.inputs] using edge) with h | h
    · obtain ⟨rfl,rfl⟩ := h
      simpa [Recipe.seed, conj, GroupLaw.assoc, inv_left] using
        closed.mult (closed.inverse seed) (Generated.of (holds x 𝟙 hx (units V)))
    · obtain ⟨rfl,rfl⟩ := h
      simpa [Recipe.seed, conj, GroupLaw.assoc, inv_left] using
        closed.mult (closed.inverse seed) (Generated.of (holds 𝟙 x (units U) hx))

theorem generated_eq_graph [DecidableEq N] (rs : List (Recipe N G)) (P : N → G → Prop)
    (units : ∀ v, P v 𝟙) (realize : ∀ r ∈ rs, r.Closed P)
    (derive : ∀ v x, P v x → PathGroup (graph rs) v x) :
    ∀ v, Generated (P v) = PathGroup (graph rs) v := by
  intro v
  funext x
  apply propext
  constructor
  · intro hx
    exact hx _ (PathGroup.closed _ v) (derive v)
  · apply PathGroup.least (graph rs) (fun v => Generated (P v)) (fun v => Generated.closed _)
    · intro v z mem
      obtain ⟨r, hr, rfl, rfl⟩ := mem_seed_iff.mp mem
      exact Generated.of (seed_mem_of_closed units r (realize _ hr))
    · intro v u a mem z hz
      obtain ⟨r, hr, rfl, e⟩ := mem_incoming_iff.mp mem
      exact Generated.conjugate a (fun _ hx => conj_mem_generated_of_closed units r (realize _ hr) e hx) hz
end MullerSchupp.DifferenceRecipes
