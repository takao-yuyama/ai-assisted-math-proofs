import FiniteCFGAssembly
import ParentCosets

/-! The checked paths in a finite coset graph. The external facts are isolated
as the usual language closure operations and the word problem theorem for
finitely generated virtually cyclic groups. -/

namespace MullerSchupp.CheckedPathLanguages
open MullerSchupp.HeadSimulation MullerSchupp.FiniteCFGAssembly MullerSchupp.GroupComparisons

abbrev Lang (X : Type) := List X → Prop
def FiniteAlphabet (X : Type) := ∃ xs : List X, ∀ x, x ∈ xs

def IsContextFree {X : Type} (L : Lang X) : Prop :=
  ∃ n, ∃ r : Rules X (Fin n), ∃ start, ∀ w, Tree r start w ↔ L w

structure Automaton (X S : Type) where
  step : S → X → S → Prop
  initial : S
  final : S → Prop

inductive Run {X S : Type} (aut : Automaton X S) : S → List X → S → Prop where
  | nil (p) : Run aut p [] p
  | cons (step : aut.step p a q) (rest : Run aut q xs r) : Run aut p (a :: xs) r

def Accepts {X S : Type} (a : Automaton X S) (w : List X) :=
  ∃ q, a.final q ∧ Run a a.initial w q

/-- Only the letter-to-letter instances of homomorphism and inverse
homomorphism and the singleton right quotient are needed. -/
structure CFLClosures : Prop where
  right : ∀ {X} {L : Lang X}, FiniteAlphabet X → IsContextFree L → ∀ b : X, IsContextFree (fun w : List X => L (w ++ [b]))
  pull : ∀ {X Y} {L : Lang Y}, FiniteAlphabet X → FiniteAlphabet Y →
    IsContextFree L → ∀ h : X → Y, IsContextFree (fun w => L (w.map h))
  regular : ∀ {X S} {L : Lang X}, FiniteAlphabet X → FiniteAlphabet S →
    IsContextFree L → ∀ m : Automaton X S, IsContextFree (fun w => L w ∧ Accepts m w)
  image : ∀ {X Y} {L : Lang X}, FiniteAlphabet X → FiniteAlphabet Y →
    IsContextFree L → ∀ h : X → Y, IsContextFree (fun w => ∃ xs, L xs ∧ xs.map h = w)

variable {T X Y G Q A B : Type}
variable [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one
local prefix:max "ι" => GroupLaw.inv

def wordProduct (f : X → G) : List X → G
  | [] => 𝟙
  | a :: xs => f a ⋆ wordProduct f xs

private theorem prod_append (f : X → G) (xs ys : List X) :
    wordProduct f (xs ++ ys) = wordProduct f xs ⋆ wordProduct f ys := by
  induction xs with
  | nil => simp [wordProduct]
  | cons a l ih => simp [wordProduct, ih, GroupLaw.assoc]

private theorem prod_map (f : Y → G) (h : X → Y) (xs : List X) :
    wordProduct f (xs.map h) = wordProduct (fun x => f (h x)) xs := by
  induction xs with
  | nil => rfl
  | cons a l ih => simp [wordProduct, ih]

private theorem cancel (x y : G) : ι x ⋆ (x ⋆ y) = y := by
  rw [← GroupLaw.assoc, GroupLaw.inv_mul, GroupLaw.one_mul]

private theorem cancel' (x y : G) : x ⋆ (ι x ⋆ y) = y := by
  rw [← GroupLaw.assoc, GroupLaw.mul_inv, GroupLaw.one_mul]

private theorem inv_inv (x : G) : ι (ι x) = x := by
  calc ι (ι x) = ι (ι x) ⋆ (ι x ⋆ x) := by simp
       _ = x := cancel _ _

private theorem target_eq (x t : G) : x ⋆ ι t = 𝟙 ↔ x = t := by
  constructor
  · intro h
    calc x = x ⋆ (ι t ⋆ t) := by simp
         _ = (x ⋆ ι t) ⋆ t := (GroupLaw.assoc ..).symm
         _ = t := by simp [h]
  · rintro rfl; simp

inductive Generated (xs : List G) : G → Prop where
  | one : Generated xs 𝟙
  | letter : g ∈ xs → Generated xs g
  | mul : Generated xs a → Generated xs b → Generated xs (a ⋆ b)
  | inv : Generated xs a → Generated xs (ι a)

/-- A cyclic subgroup with finitely many right cosets, allowing finite groups. -/
def VirtuallyCyclic (H : G → Prop) : Prop :=
  ∃ z, H z ∧ ∃ reps : List G, (∀ r ∈ reps, H r) ∧ ∀ g, H g →
    ∃ r ∈ reps, ∃ n, g = MullerSchupp.ParentCosets.pow z n ⋆ r ∨ g = ι (MullerSchupp.ParentCosets.pow z n) ⋆ r

def LocallyVC (H : MullerSchupp.ParentCosets.Subgroup G) : Prop :=
  ∀ xs : List G, (∀ x ∈ xs, H.mem x) → VirtuallyCyclic (Generated xs)

/-- The known theorem in marked form. The complete finite alphabet is
symmetric in its group values and generates precisely the indicated subgroup. -/
def VCWordProblems (G : Type) [GroupLaw G] : Prop :=
  ∀ {Y : Type} (alphabet : List Y) (f : Y → G), (∀ y, y ∈ alphabet) →
    (∀ y, ∃ y', f y' = ι (f y)) →
    VirtuallyCyclic (Generated (alphabet.map f)) → IsContextFree (fun w => wordProduct f w = 𝟙)

structure Edge (Q A : Type) where
  src : Q
  label : A
  dst : Q

inductive Chain (tab : Table G Q) (v : A → G) : Q → List (Edge Q A) → Q → Prop where
  | nil (p) : Chain tab v p [] p
  | cons (arr : tab.edge p (v a) q) (tail : Chain tab v q xs r) :
      Chain tab v p (⟨p, a, q⟩ :: xs) r

omit [GroupLaw G] in
theorem Chain.append {tab : Table G Q} {v : A → G} {xs ys : List (Edge Q A)}
    (l : Chain tab v p xs q) (r : Chain tab v q ys s) : Chain tab v p (xs ++ ys) s := by
  induction l with
  | nil => exact r
  | cons arr _ ih => exact .cons arr (ih r)

structure Geometry (tab : Table G Q) (v : A → G) (B : Type) where
  block : Q → B
  rep : Q → G
  subgroup : B → MullerSchupp.ParentCosets.Subgroup G
  localVC : ∀ b, LocallyVC (subgroup b)
  edgeBlock : ∀ {p a q}, tab.edge p (v a) q → block p = block q
  edgeWeight : ∀ {p a q}, tab.edge p (v a) q →
    (subgroup (block p)).mem ((rep p ⋆ v a) ⋆ ι (rep q))

def weight (rep : Q → G) (p : Q) (a : G) (q : Q) := rep p ⋆ a ⋆ ι (rep q)

private theorem weight_mul (rep : Q → G) (p q r : Q) (a b : G) :
    weight rep p a q ⋆ weight rep q b r = weight rep p (a ⋆ b) r := by
  simp [weight, GroupLaw.assoc, cancel]

theorem weight_inj (rep : Q → G) (p q : Q) {a b : G}
    (h : weight rep p a q = weight rep p b q) : a = b := by
  have result := congrArg (fun z => ι (rep p) ⋆ (z ⋆ rep q)) h
  simpa [weight, GroupLaw.assoc, cancel] using result

/-- Path records retain edge identities up to the final letter projection. -/
theorem path_lift {e : Evaluation T G} {tab : Table G Q} {v : A → G}
    (mulEq : e.mul = GroupLaw.mul) {xs : List A} (path : Path e tab v p q g xs) :
    ∃ es, Chain tab v p es q ∧ es ≠ [] ∧ es.map Edge.label = xs ∧ wordProduct v xs = g := by
  induction path with
  | @edge p a q arr => exact ⟨[⟨p,a,q⟩], .cons arr (.nil q), by simp, rfl, by simp [wordProduct]⟩
  | join _ _ ih jh =>
    obtain ⟨l, first, nonempty, labels, vl⟩ := ih
    obtain ⟨r, second, _, labels', vr⟩ := jh
    refine ⟨l ++ r, first.append second, ?_, ?_, ?_⟩
    · simp [nonempty]
    · simp [labels, labels']
    · rw [prod_append, vl, vr, mulEq]

theorem chain_path {e : Evaluation T G} {tab : Table G Q} {v : A → G}
    (mulEq : e.mul = GroupLaw.mul) {es : List (Edge Q A)} (walk : Chain tab v p es q) (pos : es ≠ []) :
    Path e tab v p q (wordProduct v (es.map Edge.label)) (es.map Edge.label) := by
  induction walk with
  | nil => contradiction
  | @cons p a m tail q arr rest ih =>
    cases tail with
    | nil =>
      cases rest
      simpa [wordProduct] using (Path.edge (e := e) (a := a) arr)
    | cons y ys =>
      simpa [wordProduct, mulEq] using
        (Path.join (Path.edge (e := e) arr) (ih (by simp)))

private def automaton (tab : Table G Q) (v : A → G) (p q : Q) : Automaton (Edge Q A) (Q × Bool) where
  step s x t := x.src = s.1 ∧ x.dst = t.1 ∧ tab.edge x.src (v x.label) x.dst ∧ t.2 = true
  initial := (p, false)
  final s := s = (q, true)

omit [GroupLaw G] in
private theorem run_of_chain (tab : Table G Q) (v : A → G) {p q start stop : Q}
    {es : List (Edge Q A)} (chain : Chain tab v p es q) (seen : Bool) :
    Run (automaton tab v start stop) (p, seen) es (q, seen || !es.isEmpty) := by
  induction chain generalizing seen with
  | nil => simp; exact .nil _
  | cons arr _ ih =>
    have tail := ih true
    simp at tail ⊢
    exact .cons ⟨rfl,rfl,arr,rfl⟩ tail

omit [GroupLaw G] in
private theorem chain_of_run (tab : Table G Q) (v : A → G) {start stop : Q}
    {s t : Q × Bool} {es : List (Edge Q A)}
    (run : Run (automaton tab v start stop) s es t) : Chain tab v s.1 es t.1 := by
  induction run with
  | nil => exact .nil _
  | @cons s edge t edges last step _ ih =>
    obtain ⟨p, a, q⟩ := edge
    obtain ⟨hp, hq, arr, _⟩ := step
    change p = s.1 at hp
    change q = t.1 at hq
    subst p; subst q
    exact .cons arr ih

omit [GroupLaw G] in
theorem accepts_iff (tab : Table G Q) (v : A → G) (p q : Q) (es : List (Edge Q A)) :
    Accepts (automaton tab v p q) es ↔ Chain tab v p es q ∧ es ≠ [] := by
  constructor
  · rintro ⟨t, ht, run⟩
    change t = (q, true) at ht
    subst t
    refine ⟨chain_of_run tab v run, ?_⟩
    rintro rfl
    cases run
  · rintro ⟨chain, pos⟩
    refine ⟨(q, true), rfl, ?_⟩
    have h := run_of_chain (start := p) (stop := q) tab v chain false
    change Run (automaton tab v p q) (p, false) es (q, true)
    cases es <;> simp_all



theorem isContextFree_congr {L K : Lang X} (eq : ∀ w, L w ↔ K w) (cf : IsContextFree L) : IsContextFree K := by
  obtain ⟨n, r, s, spec⟩ := cf
  exact ⟨n, r, s, fun w => (spec w).trans (eq w)⟩

theorem empty_cfl (X : Type) : IsContextFree (fun _ : List X => False) := by
  refine ⟨1, fun _ _ => False, 0, fun w => ⟨?_, False.elim⟩⟩
  intro tree
  cases tree <;> contradiction

def edgeList (qs : List Q) (as : List A) : List (Edge Q A) :=
  qs.flatMap fun p => as.flatMap fun a => qs.map fun q => ⟨p, a, q⟩

theorem edgeList_all {qs : List Q} {as : List A} (hq : ∀ q, q ∈ qs) (ha : ∀ a, a ∈ as)
    (e : Edge Q A) : e ∈ edgeList qs as := by
  obtain ⟨p,a,q⟩ := e
  simp [edgeList, List.mem_flatMap, ha, hq]

private def signedList (xs : List X) : List (Option X × Bool) :=
  (none :: xs.map some).flatMap fun x => [(x,false),(x,true)]

private theorem signedList_all {xs : List X} (all : ∀ x, x ∈ xs) (y : Option X × Bool) :
    y ∈ signedList xs := by
  obtain ⟨x,b⟩ := y
  cases x <;> cases b <;> simp [signedList, all, List.mem_flatMap]

private theorem flags_finite {qs : List Q} (all : ∀ q, q ∈ qs) : FiniteAlphabet (Q × Bool) := by
  refine ⟨qs.flatMap (fun q => [(q,false),(q,true)]), ?_⟩
  rintro ⟨q,b⟩
  cases b <;> simp [List.mem_flatMap, all]

variable {tab : Table G Q} {v : A → G}
abbrev Signed (Q A : Type) := Option (Edge Q A) × Bool

noncomputable def edgeValue (geo : Geometry tab v B) (block : B) (i : Edge Q A) : G := by
  classical
  exact if geo.block i.src = block ∧ tab.edge i.src (v i.label) i.dst then
    weight geo.rep i.src (v i.label) i.dst else 𝟙

private noncomputable def signedValue (geo : Geometry tab v B) (s : Spec Q A) (letter : Signed Q A) : G :=
  let g := match letter.1 with
    | none => weight geo.rep s.first (v s.target) s.last
    | some i => edgeValue geo (geo.block s.first) i
  if letter.2 then ι g else g

private theorem signed_symmetric (geo : Geometry tab v B) (s : Spec Q A) (y : Signed Q A) :
    ∃ y', signedValue geo s y' = ι (signedValue geo s y) := by
  obtain ⟨x,b⟩ := y
  refine ⟨(x,!b), ?_⟩
  cases b <;> simp [signedValue, inv_inv]

private theorem signed_inside (geo : Geometry tab v B) (s : Spec Q A)
    (target : (geo.subgroup (geo.block s.first)).mem (weight geo.rep s.first (v s.target) s.last))
    (y : Signed Q A) : (geo.subgroup (geo.block s.first)).mem (signedValue geo s y) := by
  classical
  let H := geo.subgroup (geo.block s.first)
  have inside (i : Edge Q A) : H.mem (edgeValue geo (geo.block s.first) i) := by
    unfold edgeValue
    split
    next ok =>
      have h := geo.edgeWeight ok.2
      change (geo.subgroup (geo.block s.first)).mem _
      rw [← ok.1]
      exact h
    next => exact H.one
  obtain ⟨x,b⟩ := y
  cases x with
  | none => cases b with
    | false => exact target
    | true => exact H.inv target
  | some i => cases b with
    | false => exact inside i
    | true => exact H.inv (inside i)

theorem chain_same_block (geo : Geometry tab v B) {es : List (Edge Q A)}
    (chain : Chain tab v p es q) : geo.block p = geo.block q := by
  induction chain with
  | nil => rfl
  | cons arr _ ih => exact (geo.edgeBlock arr).trans ih

theorem chain_weight_mem (geo : Geometry tab v B) {es : List (Edge Q A)}
    (chain : Chain tab v p es q) :
    (geo.subgroup (geo.block p)).mem (weight geo.rep p (wordProduct v (es.map Edge.label)) q) := by
  induction chain with
  | nil p => simpa [wordProduct, weight] using (geo.subgroup (geo.block p)).one
  | @cons p a m xs q arr _ ih =>
    simp only [List.map_cons, wordProduct]
    rw [← weight_mul geo.rep p m q]
    apply (geo.subgroup (geo.block p)).mul (geo.edgeWeight arr)
    rw [geo.edgeBlock arr]
    exact ih

theorem telescopes (geo : Geometry tab v B) {es : List (Edge Q A)}
    (chain : Chain tab v p es q) (block : B) (same : geo.block p = block) :
    wordProduct (edgeValue geo block) es = weight geo.rep p (wordProduct v (es.map Edge.label)) q := by
  classical
  induction chain with
  | nil => simp [wordProduct, weight]
  | @cons p a m xs q arr _ ih =>
    simp only [List.map_cons, wordProduct]
    rw [ih ((geo.edgeBlock arr).symm.trans same)]
    have h : edgeValue geo block ⟨p,a,m⟩ = weight geo.rep p (v a) m := by simp [edgeValue, same, arr]
    rw [h, weight_mul]

private def edgeInput (e : Edge Q A) : Signed Q A := (some e,false)
private def inverseTarget (Q A : Type) : Signed Q A := (none,true)

private def Passes (geo : Geometry tab v B) (s : Spec Q A) (es : List (Edge Q A)) : Prop :=
  wordProduct (signedValue geo s) (es.map edgeInput ++ [inverseTarget Q A]) = 𝟙 ∧
  Accepts (automaton tab v s.first s.last) es

private theorem passes_iff (geo : Geometry tab v B) (s : Spec Q A) (es : List (Edge Q A)) :
    Passes geo s es ↔ Chain tab v s.first es s.last ∧ es ≠ [] ∧ wordProduct v (es.map Edge.label) = v s.target := by
  unfold Passes
  rw [accepts_iff, prod_append, prod_map]
  have basic : wordProduct (signedValue geo s) [inverseTarget Q A] =
      ι (weight geo.rep s.first (v s.target) s.last) := by simp [inverseTarget, signedValue, wordProduct]
  rw [basic, target_eq]
  change (wordProduct (edgeValue geo (geo.block s.first)) es = _ ∧ _) ↔ _
  constructor
  · rintro ⟨test, chain, pos⟩
    rw [telescopes geo chain _ rfl] at test
    exact ⟨chain, pos, weight_inj geo.rep _ _ test⟩
  · rintro ⟨chain, pos, val⟩
    exact ⟨by rw [telescopes geo chain _ rfl, val], chain, pos⟩

private theorem projected_iff (geo : Geometry tab v B) (e : Evaluation T G) (mulEq : e.mul = GroupLaw.mul)
    (s : Spec Q A) (xs : List A) :
    (∃ es, Passes geo s es ∧ es.map Edge.label = xs) ↔ Path e tab v s.first s.last (v s.target) xs := by
  constructor
  · rintro ⟨es, test, rfl⟩
    obtain ⟨chain, pos, same⟩ := (passes_iff geo s es).mp test
    rw [← same]
    exact chain_path mulEq chain pos
  · intro path
    obtain ⟨es, walk, pos, eq, value⟩ := path_lift mulEq path
    exact ⟨es, (passes_iff geo s es).mpr ⟨walk, pos, eq ▸ value⟩, eq⟩



theorem path_language_cfl (closure : CFLClosures) (wp : VCWordProblems G)
    (geo : Geometry tab v B) (qs : List Q) (as : List A) (allQ : ∀ q, q ∈ qs) (allA : ∀ a, a ∈ as)
    (e : Evaluation T G) (mulEq : e.mul = GroupLaw.mul) (s : Spec Q A) :
    IsContextFree (fun xs => Path e tab v s.first s.last (v s.target) xs) := by
  classical
  by_cases inside : (geo.subgroup (geo.block s.first)).mem (weight geo.rep s.first (v s.target) s.last)
  · let edges := edgeList qs as
    have edgeAll : ∀ i, i ∈ edges := edgeList_all allQ allA
    let alphabet := signedList edges
    have all : ∀ y, y ∈ alphabet := signedList_all edgeAll
    let code := signedValue geo s
    have small := geo.localVC (geo.block s.first) (alphabet.map code) (by
      intro g member
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp member
      exact signed_inside geo s inside y)
    have kernel := wp alphabet code all (signed_symmetric geo s) small
    have quotient := closure.right ⟨alphabet, all⟩ kernel (inverseTarget Q A)
    have mapped := closure.pull ⟨edges, edgeAll⟩ ⟨alphabet, all⟩ quotient edgeInput
    have filtered : IsContextFree (Passes geo s) := closure.regular ⟨edges, edgeAll⟩ (flags_finite allQ)
      mapped (automaton tab v s.first s.last)
    exact isContextFree_congr (projected_iff geo e mulEq s) (closure.image ⟨edges, edgeAll⟩ ⟨as, allA⟩ filtered Edge.label)
  · apply isContextFree_congr (L := fun _ : List A => False) _ (empty_cfl A)
    intro xs
    constructor
    · exact False.elim
    · intro path
      obtain ⟨es, chain, _, rfl, val⟩ := path_lift mulEq path
      exact inside (val ▸ chain_weight_mem geo chain)

theorem checked_local_grammars {atoms states : Nat} {tab : Table G (Fin states)} {v : Fin atoms → G}
    (closure : CFLClosures) (wp : VCWordProblems G) (geo : Geometry tab v B)
    (e : Evaluation T G) (mulEq : e.mul = GroupLaw.mul) (s : Spec (Fin states) (Fin atoms)) :
    Nonempty (LocalCFG e tab v s) := by
  obtain ⟨width, rules, start, exactPath⟩ := path_language_cfl closure wp geo
    (List.finRange states) (List.finRange atoms) List.mem_finRange List.mem_finRange e mulEq s
  exact ⟨⟨width, rules, start, exactPath⟩⟩

theorem finite_cfg_from_geometry {letters atoms states heads : Nat}
    {e : Evaluation (Fin letters) G} {rules : HeadRules (Fin heads) (Fin letters)}
    {tab : Table G (Fin states)} {plan : Plan (Fin heads) G (Fin states)} {v : Fin atoms → G}
    (closure : CFLClosures) (wp : VCWordProblems G) (geo : Geometry tab v B)
    (mulEq : e.mul = GroupLaw.mul) (names : Naming e tab v) (cert : Certificates e rules tab plan)
    (start : Fin heads) (requested : e.one ∈ plan.gaps start) (root : plan.result start e.one = e.one)
    (original : ∀ w, e.value w = e.one → ∃ u v, Head rules start u v ∧ u ++ v = w) :
    ∃ aux, ∃ productions : List (Symbol (Fin atoms) (Fin states) (Fin aux) ×
                                Rhs (Fin letters) (Symbol (Fin atoms) (Fin states) (Fin aux))),
      ∃ startAtom : Fin atoms, ∀ w, Tree (inList productions) (.inl startAtom) w ↔ e.value w = e.one := by
  exact finite_cfg_of_local_grammars names (checked_local_grammars closure wp geo e mulEq)
    cert start requested root original



/-- States belong to a tagged union of right cosets. The edge criterion is
E*(rep p)*g = E*(rep q), written with membership in the model subgroup. -/
def cosetTable (atoms : List G) (block : Q → B) (rep : Q → G) (model : B → MullerSchupp.ParentCosets.Subgroup G) :
    Table G Q where
  atoms := atoms
  edge p g q := g ∈ atoms ∧ block p = block q ∧ (model (block p)).mem (weight rep p g q)

def cosetGeometry (atoms : List G) (block : Q → B) (rep : Q → G)
    (model : B → MullerSchupp.ParentCosets.Subgroup G) (small : ∀ b, LocallyVC (model b)) (v : A → G) :
    Geometry (cosetTable atoms block rep model) v B where
  block := block
  rep := rep
  subgroup := model
  localVC := small
  edgeBlock edge := edge.2.1
  edgeWeight edge := edge.2.2

/-- In particular the commensurator models used by the parent/child proof
have exactly its right-coset equality as the edge condition. -/
theorem commensurator_edge {atoms : List G} (block : Q → B) (rep : Q → G) (axis : B → G)
    (p q : Q) (g : G) :
    (cosetTable atoms block rep (fun b => MullerSchupp.ParentCosets.commensurator (axis b))).edge p g q ↔
      g ∈ atoms ∧ block p = block q ∧ MullerSchupp.ParentCosets.CosetEq (axis (block p)) (rep p ⋆ g) (rep q) := Iff.rfl

end MullerSchupp.CheckedPathLanguages
