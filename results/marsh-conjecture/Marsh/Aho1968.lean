import Marsh.MarshTheorem

/-!
# Aho's original indexed productions

Section 2 of Aho (JACM 15, 1968, pp. 648–650) permits a different finite
flag prefix on each nonterminal in the right-hand side of an ordinary rule.
An index rule consumes its flag and copies the remaining stack to every
right-hand-side nonterminal. Rules operate at any sentential occurrence.
Here a finite list records the ordinary rules and all entries of the finite
index tables. Flag names identify the tables. The finite auxiliary states
below realize the per-child prefixes with unary pushes, in reverse order.
This directly verifies the source-language interface of the reduced-form
construction (compare Aho, Theorem 3.1, pp. 652–653).
-/
namespace Marsh.Aho1968

open Marsh.ReturnReplay
universe u v z
variable {N : Type u} {F : Type v} {T : Type z}

abbrev Text (T : Type z) (N : Type u) (F : Type v) := List (Sum T (N × List F))
abbrev Form (T : Type z) (N : Type u) (F : Type v) := AhoNormalization.Form T N F

inductive Production (N : Type u) (F : Type v) (T : Type z)
  | ordinary (lhs : N) (rhs : Text T N F)
  | index (flag : F) (lhs : N) (rhs : AhoNormalization.Text T N)

abbrev Grammar (N : Type u) (F : Type v) (T : Type z) := List (Production N F T)

/-- Section 2 presents the index productions as a separate finite table
for each flag. The type parameters supply the three alphabets. -/
structure Tables (N : Type u) (F : Type v) (T : Type z) where
  start : N
  ordinary : List (N × Text T N F)
  index : F → List (N × AhoNormalization.Text T N)

noncomputable def Tables.rules [Finite F] (H : Tables N F T) : Grammar N F T := by
  classical
  letI := Fintype.ofFinite F
  exact H.ordinary.map (fun p => .ordinary p.1 p.2) ++
    Finset.univ.toList.flatMap (fun f => (H.index f).map (fun p => .index f p.1 p.2))

theorem Tables.ordinary_mem [Finite F] (H : Tables N F T) (a : N) (rhs : Text T N F) :
    .ordinary a rhs ∈ H.rules ↔ (a,rhs) ∈ H.ordinary := by
  classical
  simp [Tables.rules]

theorem Tables.index_mem [Finite F] (H : Tables N F T) (f : F) (a : N) (rhs : AhoNormalization.Text T N) :
    .index f a rhs ∈ H.rules ↔ (a,rhs) ∈ H.index f := by
  classical
  simp [Tables.rules]

def attach (stack : List F) : Sum T (N × List F) → Sum T (N × List F)
  | .inl t => .inl t
  | .inr (a,flags) => .inr (a,flags++stack)

inductive Expand (G : Grammar N F T) : N → List F → Form T N F → Prop
  | ordinary {a rhs σ} : .ordinary a rhs ∈ G → Expand G a σ (rhs.map (attach σ))
  | index {a f rhs σ} : .index f a rhs ∈ G → Expand G a (f::σ) (AhoNormalization.instantiate σ rhs)

inductive Step (G : Grammar N F T) : Form T N F → Form T N F → Prop
  | occurrence {a σ p} (left right : Form T N F) : Expand G a σ p →
      Step G (left ++ .inr (a,σ)::right) (left++p++right)

abbrev Steps (G : Grammar N F T) := Relation.ReflTransGen (Step G)

def Generates (G : Grammar N F T) (a : N) (σ : List F) (w : List T) : Prop :=
  Steps G [.inr (a,σ)] (w.map Sum.inl)

theorem expand_once {G : Grammar N F T} {a σ p} (e : Expand G a σ p) :
    Steps G [.inr (a,σ)] p := Relation.ReflTransGen.single (by simpa using Step.occurrence [] [] e)

theorem steps_context {G : Grammar N F T} {p q} (h : Steps G p q) (l r : Form T N F) :
    Steps G (l++p++r) (l++q++r) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    cases h with
    | occurrence x y e =>
      exact ih.tail (by simpa only [List.append_assoc,List.cons_append] using Step.occurrence (l++x) (y++r) e)

/-- Number of explicit flags on one child. The sum of these counts across
the finite grammar bounds each required auxiliary string. -/
def flagCount : Sum T (N × List F) → ℕ
  | .inl _ => 0
  | .inr x => x.2.length

def width : Production N F T → ℕ
  | .ordinary _ p => (p.map flagCount).sum
  | .index _ _ _ => 0

def capacity (G : Grammar N F T) : ℕ := (G.map width).sum

private theorem member_le_sum {n : ℕ} {l : List ℕ} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simpa using (ih h).trans (Nat.le_add_left ..)

theorem prefix_cap {G : Grammar N F T} {a rhs} (hr : .ordinary a rhs ∈ G)
    {b : N} {u : List F} (hb : Sum.inr (b,u) ∈ rhs) : u.length ≤ capacity G := by
  have h₁ := member_le_sum (List.mem_map.mpr ⟨_,hb,rfl⟩ : flagCount (.inr (b,u) : Sum T _) ∈ rhs.map flagCount)
  exact h₁.trans (member_le_sum (List.mem_map.mpr ⟨_,hr,rfl⟩ : width (.ordinary a rhs) ∈ G.map width))

abbrev State (G : Grammar N F T) := N ⊕ (N × Short F (capacity G))
abbrev AuxCode (G : Grammar N F T) := (N × Short F (capacity G)) × Option (F × Short F (capacity G))

/-- The source stack represented by a pending chain of unary pushes. -/
def decode (G : Grammar N F T) : Sum T (State G × List F) → Sum T (N × List F)
  | .inl t => .inl t
  | .inr (.inl a,σ) => .inr (a,σ)
  | .inr (.inr (a,c),σ) => .inr (a,(shortWord c).reverse++σ)

def embed (G : Grammar N F T) : Sum T (N × List F) → Sum T (State G × List F)
  | .inl t => .inl t
  | .inr (a,σ) => .inr (.inl a,σ)

def encoded (G : Grammar N F T) : Sum T (N × List F) → Sum T (State G)
  | .inl t => .inl t
  | .inr (a,u) => if h : u.reverse.length ≤ capacity G then .inr (.inr (a,shortCode h)) else .inr (.inl a)

def original (G : Grammar N F T) : Sum T N → Sum T (State G)
  | .inl t => .inl t
  | .inr a => .inr (.inl a)

def coreRule (G : Grammar N F T) : Production N F T → AhoNormalization.Production (State G) F T
  | .ordinary a p => .ordinary (.inl a) (p.map (encoded G))
  | .index f a p => .pop (.inl a) f (p.map (original G))

def Valid {G : Grammar N F T} : AuxCode G → Prop
  | ((_,u),none) => shortWord u = []
  | ((_,u),some (f,v)) => shortWord u = f::shortWord v

def auxRule (G : Grammar N F T) : AuxCode G → AhoNormalization.Production (State G) F T
  | ((a,u),none) => .ordinary (.inr (a,u)) [.inr (.inl a)]
  | ((a,u),some (f,v)) => .push (.inr (a,u)) (.inr (a,v)) f

noncomputable def extras [Finite N] [Finite F] (G : Grammar N F T) :
    List (AhoNormalization.Production (State G) F T) := by
  classical
  letI := Fintype.ofFinite (AuxCode G)
  exact ((Finset.univ.filter (Valid (G := G))).toList.map (auxRule G))

noncomputable def compiled [Finite N] [Finite F] (G : Grammar N F T) : AhoNormalization.AhoGrammar (State G) F T :=
  G.map (coreRule G) ++ extras G

theorem mem_compiled [Finite N] [Finite F] {G : Grammar N F T} {r : AhoNormalization.Production (State G) F T} :
    r ∈ compiled G ↔ (∃ p ∈ G, coreRule G p = r) ∨ (∃ c : AuxCode G, Valid c ∧ auxRule G c = r) := by
  classical
  simp [compiled,extras]

theorem core_mem [Finite N] [Finite F] {G : Grammar N F T} {p} (hp : p ∈ G) : coreRule G p ∈ compiled G :=
  mem_compiled.mpr (Or.inl ⟨p,hp,rfl⟩)

theorem aux_mem [Finite N] [Finite F] {G : Grammar N F T} {c : AuxCode G} (hc : Valid c) :
    auxRule G c ∈ compiled G := mem_compiled.mpr (Or.inr ⟨c,hc,rfl⟩)

theorem decode_encoded {G : Grammar N F T} {a rhs} (hr : .ordinary a rhs ∈ G) (σ : List F) :
    (AhoNormalization.instantiate σ (rhs.map (encoded G))).map (decode G) = rhs.map (attach σ) := by
  simp only [AhoNormalization.instantiate,List.map_map]
  apply List.map_congr_left
  intro x hx
  cases x with
  | inl t => rfl
  | inr x =>
    obtain ⟨b,u⟩ := x
    have hl : u.reverse.length ≤ capacity G := by simpa using prefix_cap hr hx
    simp only [Function.comp_apply,encoded,dite_eq_left hl,AhoNormalization.attach,decode,decode_short,List.reverse_reverse,attach]

theorem decode_original (G : Grammar N F T) (σ : List F) (rhs : AhoNormalization.Text T N) :
    (AhoNormalization.instantiate σ (rhs.map (original G))).map (decode G) =
      AhoNormalization.instantiate σ rhs := by
  simp only [AhoNormalization.instantiate,List.map_map]
  apply List.map_congr_left
  rintro (t|a) _ <;> rfl

theorem embed_original (G : Grammar N F T) (σ : List F) (rhs : AhoNormalization.Text T N) :
    (AhoNormalization.instantiate σ rhs).map (embed G) =
      AhoNormalization.instantiate σ (rhs.map (original G)) := by
  simp only [AhoNormalization.instantiate,List.map_map]
  apply List.map_congr_left
  rintro (t|a) _ <;> rfl

/-- A local use of a particular three-form production, prior to its grammar membership test. -/
inductive Action {X : Type*} : AhoNormalization.Production X F T → X → List F → AhoNormalization.Form T X F → Prop
  | ordinary {a σ p} : Action (.ordinary a p) a σ (AhoNormalization.instantiate σ p)
  | push {a b f σ} : Action (.push a b f) a σ [.inr (b,f::σ)]
  | pop {a f σ p} : Action (.pop a f p) a (f::σ) (AhoNormalization.instantiate σ p)

theorem expansion_action {X : Type*} {H : AhoNormalization.AhoGrammar X F T} {a σ p}
    (e : AhoNormalization.Expand H a σ p) : ∃ r ∈ H, Action r a σ p := by
  cases e with
  | ordinary hr => exact ⟨_,hr,.ordinary⟩
  | push hr => exact ⟨_,hr,.push⟩
  | pop hr => exact ⟨_,hr,.pop⟩

theorem core_sound {G : Grammar N F T} {p : Production N F T} (hp : p ∈ G)
    {a σ out} (e : Action (coreRule G p) a σ out) :
    Steps G [decode G (.inr (a,σ))] (out.map (decode G)) := by
  cases p with
  | ordinary a rhs =>
    cases e with
    | ordinary => rw [decode_encoded hp]; exact expand_once (.ordinary hp)
  | index f a rhs =>
    cases e with
    | pop => rw [decode_original]; exact expand_once (.index hp)

theorem aux_sound {G : Grammar N F T} {c : AuxCode G} (hc : Valid c)
    {a σ out} (e : Action (auxRule G c) a σ out) :
    Steps G [decode G (.inr (a,σ))] (out.map (decode G)) := by
  obtain ⟨⟨b,u⟩,k⟩ := c
  cases k with
  | none =>
    cases e with
    | ordinary =>
      change shortWord u = [] at hc
      simp [decode,AhoNormalization.instantiate,AhoNormalization.attach,hc]
      exact .refl
  | some pair =>
    obtain ⟨f,v⟩ := pair
    cases e with
    | push =>
      change shortWord u = f::shortWord v at hc
      simp [decode,hc,List.append_assoc]
      exact .refl

theorem decode_expand [Finite N] [Finite F] {G : Grammar N F T} {a σ out}
    (e : AhoNormalization.Expand (compiled G) a σ out) :
    Steps G [decode G (.inr (a,σ))] (out.map (decode G)) := by
  obtain ⟨r,hr,act⟩ := expansion_action e
  rcases mem_compiled.mp hr with ⟨p,hp,rfl⟩ | ⟨c,hc,rfl⟩
  · exact core_sound hp act
  · exact aux_sound hc act

theorem decode_step [Finite N] [Finite F] {G : Grammar N F T} {p q}
    (e : AhoNormalization.Step (compiled G) p q) :
    Steps G (p.map (decode G)) (q.map (decode G)) := by
  cases e with
  | at_occurrence l r h =>
    simpa only [List.map_append,List.map_cons,List.cons_append,List.nil_append,List.append_assoc] using
      steps_context (decode_expand h) (l.map (decode G)) (r.map (decode G))

theorem decode_steps [Finite N] [Finite F] {G : Grammar N F T} {p q}
    (e : AhoNormalization.Steps (compiled G) p q) :
    Steps G (p.map (decode G)) (q.map (decode G)) := by
  induction e with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (decode_step step)


theorem short_length {k : ℕ} (c : Short F k) : (shortWord c).length ≤ k := by
  change (List.ofFn c.2).length ≤ _
  rw [List.length_ofFn]
  exact Nat.le_of_lt_succ c.1.isLt

/-- Starting with the pending pushes in execution order yields precisely
their reversal before the inherited stack. -/
theorem run_aux [Finite N] [Finite F] (G : Grammar N F T) (a : N) (flags : List F)
    (u : Short F (capacity G)) (hu : shortWord u = flags) (σ : List F) :
    AhoNormalization.Steps (compiled G) [.inr (.inr (a,u),σ)] [.inr (.inl a,flags.reverse++σ)] := by
  induction flags generalizing u σ with
  | nil =>
    have good : Valid (G := G) ((a,u),none) := hu
    have step := AhoNormalization.expand_once (AhoNormalization.Expand.ordinary (σ := σ) (aux_mem good))
    simpa [auxRule,AhoNormalization.instantiate,AhoNormalization.attach] using step
  | cons f fs ih =>
    have bound := short_length u
    rw [hu,List.length_cons] at bound
    let v := shortCode (w := fs) (h := capacity G) (by omega)
    have hv : shortWord v = fs := decode_short _
    have good : Valid (G := G) ((a,u),some (f,v)) := by
      change shortWord u = f::shortWord v
      rw [hu,hv]
    have step := AhoNormalization.expand_once (AhoNormalization.Expand.push (σ := σ) (aux_mem good))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using step.trans (ih v hv (f::σ))

theorem realize_child [Finite N] [Finite F] (G : Grammar N F T) (σ : List F) (x : Sum T (N × List F))
    (bound : flagCount x ≤ capacity G) :
    AhoNormalization.Steps (compiled G) [AhoNormalization.attach σ (encoded G x)] [embed G (attach σ x)] := by
  cases x with
  | inl t => exact .refl
  | inr p =>
    obtain ⟨a,fs⟩ := p
    have b : fs.reverse.length ≤ capacity G := by simpa [flagCount] using bound
    have run := run_aux G a fs.reverse (shortCode b) (decode_short _) σ
    simpa only [encoded,dite_eq_left b,AhoNormalization.attach,embed,attach,List.reverse_reverse] using run

theorem realize_rhs [Finite N] [Finite F] (G : Grammar N F T) (σ : List F) (rhs : Text T N F)
    (bounded : ∀ x ∈ rhs, flagCount x ≤ capacity G) :
    AhoNormalization.Steps (compiled G) (AhoNormalization.instantiate σ (rhs.map (encoded G)))
      ((rhs.map (attach σ)).map (embed G)) := by
  induction rhs with
  | nil => exact .refl
  | cons x xs ih =>
    have step := AhoNormalization.steps_append (realize_child G σ x (bounded x (List.mem_cons_self ..)))
      (ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy)))
    simpa only [AhoNormalization.instantiate,List.map_cons,List.singleton_append] using step

theorem embed_expand [Finite N] [Finite F] {G : Grammar N F T} {a σ out} (e : Expand G a σ out) :
    AhoNormalization.Steps (compiled G) [embed G (.inr (a,σ))] (out.map (embed G)) := by
  cases e with
  | @ordinary rhs σ hr =>
    have rule : AhoNormalization.Production.ordinary (Sum.inl a) (rhs.map (encoded G)) ∈ compiled G := core_mem hr
    apply (AhoNormalization.expand_once (AhoNormalization.Expand.ordinary (σ := σ) rule)).trans
    apply realize_rhs
    intro x hx
    cases x with
    | inl t => exact Nat.zero_le _
    | inr p => exact prefix_cap hr hx
  | @index f rhs σ hr =>
    have rule : AhoNormalization.Production.pop (Sum.inl a) f (rhs.map (original G)) ∈ compiled G := core_mem hr
    rw [embed_original]
    exact AhoNormalization.expand_once (.pop rule)

theorem embed_step [Finite N] [Finite F] {G : Grammar N F T} {p q} (e : Step G p q) :
    AhoNormalization.Steps (compiled G) (p.map (embed G)) (q.map (embed G)) := by
  cases e with
  | occurrence l r h =>
    simpa only [List.map_append,List.map_cons,List.cons_append,List.nil_append,List.append_assoc] using
      AhoNormalization.steps_context (embed_expand h) (l.map (embed G)) (r.map (embed G))

theorem embed_steps [Finite N] [Finite F] {G : Grammar N F T} {p q} (e : Steps G p q) :
    AhoNormalization.Steps (compiled G) (p.map (embed G)) (q.map (embed G)) := by
  induction e with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (embed_step step)

/-- Language equivalence on every original nonterminal at every stack. -/
theorem language_iff [Finite N] [Finite F] (G : Grammar N F T) (a : N) (σ : List F) (w : List T) :
    Generates G a σ w ↔ AhoNormalization.Generates (compiled G) (.inl a) σ w := by
  constructor
  · intro h
    have h' := embed_steps h
    have eq : (embed G ∘ Sum.inl : T → _) = Sum.inl := rfl
    simpa only [AhoNormalization.Generates,List.map_singleton,embed,List.map_map,eq] using h'
  · intro h
    have h' := decode_steps h
    have eq : (decode G ∘ Sum.inl : T → _) = Sum.inl := rfl
    simpa only [Generates,List.map_singleton,decode,List.map_map,eq] using h'

#print axioms decode_steps
#print axioms embed_steps
#print axioms language_iff

/-- No indexed grammar in Aho's original syntax generates all and only
the equal-count three-letter words, starting at its empty-stack sentence symbol. -/
theorem not_generates_mix [Finite N] [Finite F] (G : Grammar N F Marsh.BalancedBlocks.Letter) (start : N) :
    ¬ (∀ w, Generates G start [] w ↔ Marsh.BalancedGrammar.InMIX w) := by
  intro eq
  apply Marsh.not_generates_mix (compiled G) (.inl start)
  intro w
  exact (language_iff G start [] w).symm.trans (eq w)

theorem Tables.not_generates_mix [Finite N] [Finite F] (H : Tables N F Marsh.BalancedBlocks.Letter) :
    ¬ (∀ w, Generates H.rules H.start [] w ↔ Marsh.BalancedGrammar.InMIX w) := Marsh.Aho1968.not_generates_mix H.rules H.start

/-- Every original indexed grammar whose full language is balanced misses
at least one balanced word. -/
theorem Tables.exists_inMIX_not_generates [Finite N] [Finite F] (H : Tables N F Marsh.BalancedBlocks.Letter)
    (sound : ∀ w, Generates H.rules H.start [] w → Marsh.BalancedGrammar.InMIX w) :
    ∃ w, Marsh.BalancedGrammar.InMIX w ∧ ¬ Generates H.rules H.start [] w := by
  classical
  by_contra! h
  exact Tables.not_generates_mix H (fun w => ⟨sound w,h w⟩)

#print axioms not_generates_mix
#print axioms Tables.not_generates_mix
#print axioms Tables.exists_inMIX_not_generates

end Marsh.Aho1968
