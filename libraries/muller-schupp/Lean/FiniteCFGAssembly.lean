import HeadSimulation

/-! Grafting grammars for checked paths into the atom grammar.
The path grammar starts independently for each pair of endpoints and target.
Its terminal letters are atom names, which become ordinary nonterminals.
All productions have bounded length; there are no nonterminals indexed by
an arbitrary intermediate product in the group. -/

namespace MullerSchupp.FiniteCFGAssembly
open MullerSchupp.HeadSimulation

inductive Rhs (L V : Type) where
  | empty | letter (x : L) | unit (v : V)
  | pair (v w : V) | triple (u v w : V)

abbrev Rules (L V : Type) := V → Rhs L V → Prop

inductive Tree {L V : Type} (rules : Rules L V) : V → List L → Prop where
  | empty (r : rules n .empty) : Tree rules n []
  | letter (r : rules n (.letter x)) : Tree rules n [x]
  | unit (r : rules n (.unit m)) (d : Tree rules m w) : Tree rules n w
  | pair (r : rules n (.pair a b)) (x : Tree rules a u) (y : Tree rules b v) :
      Tree rules n (u ++ v)
  | triple (r : rules n (.triple a b c)) (x : Tree rules a u) (y : Tree rules b v)
      (z : Tree rules c w) : Tree rules n ((u ++ v) ++ w)

inductive Subst {A T : Type} (L : A → List T → Prop) : List A → List T → Prop where
  | nil : Subst L [] []
  | cons (word : L a u) (rest : Subst L as v) : Subst L (a :: as) (u ++ v)

theorem Subst.append {A T : Type} {L : A → List T → Prop} {as bs : List A} {u v : List T} (x : Subst L as u) (y : Subst L bs v) :
    Subst L (as ++ bs) (u ++ v) := by
  induction x with
  | nil => simpa using y
  | cons first _ ih => simpa [List.append_assoc] using Subst.cons first ih

theorem Subst.split {A T : Type} {L : A → List T → Prop} {as bs : List A}
    {w : List T} (d : Subst L (as ++ bs) w) : ∃ u v, Subst L as u ∧ Subst L bs v ∧ u ++ v = w := by
  induction as generalizing w with
  | nil => exact ⟨[], _, .nil, d, rfl⟩
  | cons a as ih =>
    cases d with
    | cons first rest =>
      obtain ⟨u, v, part, rem, rfl⟩ := ih rest
      exact ⟨_, _, .cons first part, rem, List.append_assoc ..⟩

theorem Subst.singleton {A T : Type} {L : A → List T → Prop} {a : A} {w : List T} (d : Subst L [a] w) : L a w := by
  cases d with
  | cons first rest => cases rest; simpa using first

private theorem single {A T : Type} {L : A → List T → Prop} {a : A} {w : List T} (h : L a w) :
    Subst L [a] w := by simpa using Subst.cons h Subst.nil

structure Spec (Q A : Type) where
  first : Q
  last : Q
  target : A

abbrev Symbol (A Q V : Type) := Sum A (Spec Q A × V)

structure Fragments (A Q V : Type) where
  rules : Spec Q A → Rules A V
  start : Spec Q A → V

variable {A Q V T G : Type}

def aux (s : Spec Q A) (v : V) : Symbol A Q V := .inr (s, v)

inductive Assembly (e : Evaluation T G) (tab : Table G Q) (value : A → G)
    (f : Fragments A Q V) : Rules T (Symbol A Q V) where
  | empty (h : value a = e.one) : Assembly e tab value f (.inl a) .empty
  | letter (h : value a = e.value [x]) : Assembly e tab value f (.inl a) (.letter x)
  | pair (known : value d ∈ tab.atoms) (h : e.mul (value a) (value b) = value d) :
      Assembly e tab value f (.inl d) (.pair (.inl a) (.inl b))
  | triple (known : value d ∈ tab.atoms) (h : e.mul (e.mul (value a) (value b)) (value c) = value d) :
      Assembly e tab value f (.inl d) (.triple (.inl a) (.inl b) (.inl c))
  | start (s : Spec Q A) (known : value s.target ∈ tab.atoms) :
      Assembly e tab value f (.inl s.target) (.unit (aux s (f.start s)))
  | fragEmpty (r : f.rules s n .empty) : Assembly e tab value f (aux s n) .empty
  | fragLetter (r : f.rules s n (.letter a)) : Assembly e tab value f (aux s n) (.unit (.inl a))
  | fragUnit (r : f.rules s n (.unit v)) : Assembly e tab value f (aux s n) (.unit (aux s v))
  | fragPair (r : f.rules s n (.pair u v)) : Assembly e tab value f (aux s n) (.pair (aux s u) (aux s v))
  | fragTriple (r : f.rules s n (.triple u v w)) :
      Assembly e tab value f (aux s n) (.triple (aux s u) (aux s v) (aux s w))

private abbrev AT (e : Evaluation T G) (tab : Table G Q) (value : A → G)
    (f : Fragments A Q V) := Tree (Assembly e tab value f)

theorem graft {e : Evaluation T G} {tab : Table G Q} {value : A → G} {f : Fragments A Q V}
    {s : Spec Q A} {v : V} {labels : List A} (tree : Tree (f.rules s) v labels)
    (filled : Subst (fun a w => AT e tab value f (.inl a) w) labels w) :
    AT e tab value f (aux s v) w := by
  induction tree generalizing w with
  | empty r => cases filled; exact .empty (.fragEmpty r)
  | letter r => exact .unit (.fragLetter r) filled.singleton
  | unit r _ ih => exact .unit (.fragUnit r) (ih filled)
  | pair r _ _ left right =>
    obtain ⟨u, v, first, second, rfl⟩ := filled.split
    exact .pair (.fragPair r) (left first) (right second)
  | triple r _ _ _ left middle right =>
    obtain ⟨uv, w, firstTwo, third, rfl⟩ := filled.split
    obtain ⟨u, v, first, second, rfl⟩ := firstTwo.split
    exact .triple (.fragTriple r) (left first) (middle second) (right third)

/-- A nonempty path, written as a tree of concatenations. All labels are
atom indices. The product is kept in the same parenthesization as the path. -/
inductive Path (e : Evaluation T G) (tab : Table G Q) (value : A → G) :
    Q → Q → G → List A → Prop where
  | edge (arrow : tab.edge p (value a) q) : Path e tab value p q (value a) [a]
  | join (left : Path e tab value p q a xs) (right : Path e tab value q r b ys) :
      Path e tab value p r (e.mul a b) (xs ++ ys)

def Exact (e : Evaluation T G) (tab : Table G Q) (value : A → G) (f : Fragments A Q V) : Prop :=
  ∀ s xs, Tree (f.rules s) (f.start s) xs ↔ Path e tab value s.first s.last (value s.target) xs

theorem fill_path {e : Evaluation T G} {tab : Table G Q} {value : A → G}
    (path : Path e tab value p q g xs)
    (filled : Subst (fun a w => Builds e tab (.atom (value a)) w) xs w) :
    Builds e tab (.path p q g) w := by
  induction path generalizing w with
  | edge arr => exact .edge arr filled.singleton
  | join _ _ left right =>
    obtain ⟨u, v, first, second, rfl⟩ := filled.split
    exact .join (left first) (right second)



private def Meaning (e : Evaluation T G) (tab : Table G Q) (value : A → G)
    (f : Fragments A Q V) (n : Symbol A Q V) (w : List T) : Prop :=
  match n with
  | .inl a => Builds e tab (.atom (value a)) w
  | .inr (s, v) => ∃ xs, Tree (f.rules s) v xs ∧ Subst (fun a u => Builds e tab (.atom (value a)) u) xs w

private theorem assembly_sound {e : Evaluation T G} {tab : Table G Q} {value : A → G}
    {f : Fragments A Q V} (correct : Exact e tab value f)
    (d : AT e tab value f n w) : Meaning e tab value f n w := by
  induction d with
  | empty rule =>
    cases rule with
    | empty h => simp only [Meaning]; exact h ▸ Builds.empty
    | fragEmpty r => exact ⟨[], .empty r, .nil⟩
  | letter rule =>
    cases rule with
    | letter h => simp only [Meaning]; exact h ▸ Builds.letter _
  | unit rule _ ih =>
    cases rule with
    | start s known =>
      obtain ⟨xs, frag, sub⟩ := ih
      exact Builds.finish (fill_path ((correct s xs).mp frag) sub) known
    | fragLetter r => exact ⟨_, .letter r, single ih⟩
    | fragUnit r => obtain ⟨xs, frag, sub⟩ := ih; exact ⟨xs, .unit r frag, sub⟩
  | pair rule _ _ ih jh =>
    cases rule with
    | pair known h => simp only [Meaning]; exact h ▸ Builds.two ih jh (h ▸ known)
    | fragPair r =>
      obtain ⟨xs, first, sub1⟩ := ih
      obtain ⟨ys, second, sub2⟩ := jh
      exact ⟨_, .pair r first second, sub1.append sub2⟩
  | triple rule _ _ _ ih jh kh =>
    cases rule with
    | triple known h => simp only [Meaning]; exact h ▸ Builds.three ih jh kh (h ▸ known)
    | fragTriple r =>
      obtain ⟨xs, first, sub1⟩ := ih
      obtain ⟨ys, second, sub2⟩ := jh
      obtain ⟨zs, third, sub3⟩ := kh
      exact ⟨_, .triple r first second third, (sub1.append sub2).append sub3⟩

/-- Every derivable atom value must have a terminal name in the path
alphabet. In the intended application this is an enumeration of D₀. -/
structure Naming (e : Evaluation T G) (tab : Table G Q) (value : A → G) where
  empty : ∃ a, value a = e.one
  letter (x : T) : ∃ a, value a = e.value [x]
  known (g : G) : g ∈ tab.atoms → ∃ a, value a = g

private def Reifies (e : Evaluation T G) (tab : Table G Q) (value : A → G)
    (f : Fragments A Q V) (i : Item G Q) (w : List T) : Prop :=
  match i with
  | .atom g => (∃ a, value a = g) ∧ ∀ a, value a = g → AT e tab value f (.inl a) w
  | .path p q g => ∃ xs, Path e tab value p q g xs ∧ Subst (fun a u => AT e tab value f (.inl a) u) xs w

private theorem assembly_complete {e : Evaluation T G} {tab : Table G Q} {value : A → G}
    {f : Fragments A Q V} (names : Naming e tab value) (correct : Exact e tab value f)
    (d : Builds e tab i w) : Reifies e tab value f i w := by
  induction d with
  | empty => exact ⟨names.empty, fun _ h => .empty (.empty h)⟩
  | letter x => exact ⟨names.letter x, fun _ h => .letter (.letter h)⟩
  | two _ _ known ih jh =>
    obtain ⟨a, ha⟩ := ih.1
    obtain ⟨b, hb⟩ := jh.1
    refine ⟨names.known _ known, fun c hc => .pair (.pair (hc ▸ known) ?_) (ih.2 a ha) (jh.2 b hb)⟩
    rw [ha, hb, hc]
  | three _ _ _ known ih jh kh =>
    obtain ⟨a, ha⟩ := ih.1
    obtain ⟨b, hb⟩ := jh.1
    obtain ⟨c, hc⟩ := kh.1
    refine ⟨names.known _ known, fun d hd => .triple (.triple (hd ▸ known) ?_) (ih.2 a ha) (jh.2 b hb) (kh.2 c hc)⟩
    rw [ha, hb, hc, hd]
  | edge arrow _ ih =>
    obtain ⟨a, ha⟩ := ih.1
    exact ⟨[a], ha ▸ Path.edge (a := a) (ha ▸ arrow), single (ih.2 a ha)⟩
  | join _ _ ih jh =>
    obtain ⟨xs, first, sub1⟩ := ih
    obtain ⟨ys, second, sub2⟩ := jh
    exact ⟨_, .join first second, sub1.append sub2⟩
  | @finish p q g u _ known ih =>
    obtain ⟨xs, path, sub⟩ := ih
    refine ⟨names.known _ known, fun d hd => ?_⟩
    let s : Spec Q A := ⟨p, q, d⟩
    have recognized := (correct s xs).mpr (show Path e tab value p q (value d) xs from hd ▸ path)
    exact .unit (.start s (hd ▸ known)) (graft recognized sub)

theorem atom_tree_iff {e : Evaluation T G} {tab : Table G Q} {value : A → G}
    {f : Fragments A Q V} (names : Naming e tab value) (correct : Exact e tab value f)
    (a : A) (w : List T) :
    Tree (Assembly e tab value f) (.inl a) w ↔ Builds e tab (.atom (value a)) w := by
  constructor
  · exact fun tree => assembly_sound correct tree
  · exact fun d => (assembly_complete names correct d).2 a rfl



/-! Finite production lists. The predicates used to specify a local grammar
need not be decidable effectively. Classical filtering suffices for existence. -/

def symbols (atoms states localVars : Nat) : List (Symbol (Fin atoms) (Fin states) (Fin localVars)) :=
  (List.finRange atoms).map Sum.inl ++
    (List.finRange states).flatMap fun p => (List.finRange states).flatMap fun q =>
      (List.finRange atoms).flatMap fun a => (List.finRange localVars).map fun v =>
        aux ⟨p, q, a⟩ v

theorem mem_symbols (n : Symbol (Fin atoms) (Fin states) (Fin localVars)) :
    n ∈ symbols atoms states localVars := by
  cases n with
  | inl a => simp [symbols]
  | inr t =>
    obtain ⟨⟨p, q, a⟩, v⟩ := t
    simp [symbols, aux, List.mem_flatMap]

def rightSides (letters : List L) (vars : List V) : List (Rhs L V) :=
  [.empty] ++ letters.map Rhs.letter ++ vars.map Rhs.unit ++
    (vars.flatMap fun x => vars.map fun y => .pair x y) ++
    (vars.flatMap fun x => vars.flatMap fun y => vars.map fun z => .triple x y z)

theorem mem_rightSides {letters : List L} {vars : List V}
    (ha : ∀ x, x ∈ letters) (hv : ∀ v, v ∈ vars) (rhs : Rhs L V) :
    rhs ∈ rightSides letters vars := by
  cases rhs <;> simp [rightSides, List.mem_flatMap, ha, hv]

noncomputable def compiledRules {l a q v : Nat} {G : Type}
    (e : Evaluation (Fin l) G) (tab : Table G (Fin q)) (value : Fin a → G)
    (f : Fragments (Fin a) (Fin q) (Fin v)) :
    List (Symbol (Fin a) (Fin q) (Fin v) × Rhs (Fin l) (Symbol (Fin a) (Fin q) (Fin v))) := by
  classical
  let vars := symbols a q v
  let rhs := rightSides (List.finRange l) vars
  exact (vars.flatMap fun n => rhs.map (Prod.mk n)).filter fun rule =>
    decide (Assembly e tab value f rule.1 rule.2)

def inList (rs : List (V × Rhs L V)) : Rules L V := fun n rhs => (n, rhs) ∈ rs

theorem listed_iff {l a q v : Nat} {e : Evaluation (Fin l) G} {tab : Table G (Fin q)}
    {value : Fin a → G} {f : Fragments (Fin a) (Fin q) (Fin v)} (n rhs) :
    inList (compiledRules e tab value f) n rhs ↔ Assembly e tab value f n rhs := by
  classical
  have allRhs := mem_rightSides (fun x : Fin l => List.mem_finRange x) mem_symbols rhs
  simp [inList, compiledRules, List.mem_flatMap, mem_symbols, allRhs]

theorem Tree.transfer {L V : Type} {r s : Rules L V} (h : ∀ n rhs, r n rhs → s n rhs)
    {n : V} {xs : List L} (tree : Tree r n xs) : Tree s n xs := by
  induction tree with
  | empty p => exact .empty (h _ _ p)
  | letter p => exact .letter (h _ _ p)
  | unit p _ ih => exact .unit (h _ _ p) ih
  | pair p _ _ ih jh => exact .pair (h _ _ p) ih jh
  | triple p _ _ _ ih jh kh => exact .triple (h _ _ p) ih jh kh

theorem finite_cfg_iff {letters atoms states localVars : Nat}
    {e : Evaluation (Fin letters) G} {tab : Table G (Fin states)} {value : Fin atoms → G}
    {f : Fragments (Fin atoms) (Fin states) (Fin localVars)}
    (names : Naming e tab value) (correct : Exact e tab value f) (a : Fin atoms) (w : List (Fin letters)) :
    Tree (inList (compiledRules e tab value f)) (.inl a) w ↔ Builds e tab (.atom (value a)) w := by
  rw [← atom_tree_iff names correct]
  exact ⟨fun t => t.transfer (fun n r => (listed_iff n r).mp),
         fun t => t.transfer (fun n r => (listed_iff n r).mpr)⟩

theorem head_to_finite_cfg {letters atoms states localVars : Nat} {N : Type}
    {e : Evaluation (Fin letters) G} {rules : HeadRules N (Fin letters)}
    {tab : Table G (Fin states)} {plan : Plan N G (Fin states)}
    {value : Fin atoms → G} {f : Fragments (Fin atoms) (Fin states) (Fin localVars)}
    (names : Naming e tab value) (correct : Exact e tab value f) (cert : Certificates e rules tab plan)
    (start : N) (requested : e.one ∈ plan.gaps start) (root : plan.result start e.one = e.one)
    (original : ∀ w, e.value w = e.one → ∃ u v, Head rules start u v ∧ u ++ v = w) :
    ∃ startAtom : Fin atoms, ∀ w,
      Tree (inList (compiledRules e tab value f)) (.inl startAtom) w ↔ e.value w = e.one := by
  obtain ⟨a, ha⟩ := names.empty
  refine ⟨a, fun w => ?_⟩
  rw [finite_cfg_iff names correct, ha]
  exact word_problem_eq cert start requested root original w



def Rhs.rename (decode : W → V) : Rhs L W → Rhs L V
  | .empty => .empty
  | .letter x => .letter x
  | .unit u => .unit (decode u)
  | .pair u v => .pair (decode u) (decode v)
  | .triple u v w => .triple (decode u) (decode v) (decode w)

def pull (r : Rules L V) (decode : W → V) : Rules L W :=
  fun n rhs => r (decode n) (rhs.rename decode)

theorem tree_decode {L V W : Type} {r : Rules L V} {decode : W → V} {n : W} {xs : List L}
    (d : Tree (pull r decode) n xs) : Tree r (decode n) xs := by
  induction d with
  | empty p => exact .empty p
  | letter p => exact .letter p
  | unit p _ ih => exact .unit p ih
  | pair p _ _ ih jh => exact .pair p ih jh
  | triple p _ _ _ ih jh kh => exact .triple p ih jh kh

theorem tree_encode {L V W : Type} {r : Rules L V} {decode : W → V} {encode : V → W}
    (sectionEq : ∀ n, decode (encode n) = n) {n : V} {xs : List L}
    (d : Tree r n xs) : Tree (pull r decode) (encode n) xs := by
  induction d with
  | empty p => exact .empty (by simpa [pull, Rhs.rename, sectionEq] using p)
  | letter p => exact .letter (by simpa [pull, Rhs.rename, sectionEq] using p)
  | unit p _ ih => exact .unit (by simpa [pull, Rhs.rename, sectionEq] using p) ih
  | pair p _ _ ih jh => exact .pair (by simpa [pull, Rhs.rename, sectionEq] using p) ih jh
  | triple p _ _ _ ih jh kh => exact .triple (by simpa [pull, Rhs.rename, sectionEq] using p) ih jh kh

/-- A separately supplied CFG for a single pair of endpoints and target. -/
structure LocalCFG (e : Evaluation T G) (tab : Table G Q) (value : A → G) (s : Spec Q A) where
  width : Nat
  rules : Rules A (Fin width)
  start : Fin width
  exactPath : ∀ xs, Tree rules start xs ↔ Path e tab value s.first s.last (value s.target) xs

private def specs (a q : Nat) : List (Spec (Fin q) (Fin a)) :=
  (List.finRange q).flatMap fun p => (List.finRange q).flatMap fun t =>
    (List.finRange a).map fun v => ⟨p, t, v⟩

private theorem mem_specs (s : Spec (Fin q) (Fin a)) : s ∈ specs a q := by
  obtain ⟨p, t, v⟩ := s
  simp [specs, List.mem_flatMap]

private theorem mem_le_sum (l : List Nat) (k : Nat) (h : k ∈ l) : k ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons n l ih =>
    have hh := List.mem_cons.mp h
    simp only [List.sum_cons]
    cases hh with
    | inl e => omega
    | inr e => have := ih e; omega

theorem common_alphabet {n q : Nat} {e : Evaluation T G} {tab : Table G (Fin q)} {value : Fin n → G}
    (supplied : ∀ s, Nonempty (LocalCFG e tab value s)) :
    ∃ v, ∃ f : Fragments (Fin n) (Fin q) (Fin v), Exact e tab value f := by
  classical
  let localCfg := fun s => Classical.choice (supplied s)
  let total := ((specs n q).map (fun s => (localCfg s).width)).sum
  have bound (s : Spec (Fin q) (Fin n)) : (localCfg s).width ≤ total :=
    mem_le_sum _ _ (List.mem_map.mpr ⟨s, mem_specs s, rfl⟩)
  let enc (s : Spec (Fin q) (Fin n)) (i : Fin (localCfg s).width) : Fin total :=
    ⟨i.val, Nat.lt_of_lt_of_le i.isLt (bound s)⟩
  let dec (s : Spec (Fin q) (Fin n)) (j : Fin total) : Fin (localCfg s).width :=
    if small : j.val < (localCfg s).width then ⟨j.val, small⟩ else (localCfg s).start
  have sectionEq (s i) : dec s (enc s i) = i := by simp [dec, enc, i.isLt]
  refine ⟨total, ⟨fun s => pull (localCfg s).rules (dec s), fun s => enc s (localCfg s).start⟩, ?_⟩
  intro s xs
  change Tree (pull (localCfg s).rules (dec s)) (enc s (localCfg s).start) xs ↔ _
  rw [← (localCfg s).exactPath]
  exact ⟨fun h => by simpa only [sectionEq] using tree_decode h,
         fun h => tree_encode (sectionEq s) h⟩

/-- Existence version with one finite CFG per path language. Its auxiliary
alphabet size may depend on the endpoints and the target. -/
theorem finite_cfg_of_local_grammars {letters atoms states : Nat} {N : Type}
    {e : Evaluation (Fin letters) G} {rules : HeadRules N (Fin letters)}
    {tab : Table G (Fin states)} {plan : Plan N G (Fin states)} {value : Fin atoms → G}
    (names : Naming e tab value) (supplied : ∀ s, Nonempty (LocalCFG e tab value s))
    (cert : Certificates e rules tab plan) (start : N)
    (requested : e.one ∈ plan.gaps start) (root : plan.result start e.one = e.one)
    (original : ∀ w, e.value w = e.one → ∃ u v, Head rules start u v ∧ u ++ v = w) :
    ∃ v, ∃ productions : List (Symbol (Fin atoms) (Fin states) (Fin v) ×
                                Rhs (Fin letters) (Symbol (Fin atoms) (Fin states) (Fin v))),
      ∃ startAtom : Fin atoms, ∀ w, Tree (inList productions) (.inl startAtom) w ↔ e.value w = e.one := by
  obtain ⟨v, f, correct⟩ := common_alphabet supplied
  exact ⟨v, compiledRules e tab value f, head_to_finite_cfg names correct cert start requested root original⟩

end MullerSchupp.FiniteCFGAssembly
