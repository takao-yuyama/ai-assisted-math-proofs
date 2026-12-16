import CheckedPathLanguages

/-! A finite CFG for integer-weighted walks, constructed by contracting
adjacent bounded partial walks. The grammar emits the original edge labels. -/

namespace TreeAdjoiningLanguages.CyclicPathGrammar
open MullerSchupp.FiniteCFGAssembly MullerSchupp.CheckedPathLanguages

variable {X S P : Type}

def Bounded (M : Nat) (z : Int) := -(M : Int) ≤ z ∧ z ≤ (M : Int)

private def Mergeable (M : Nat) (f : P → Int) (xs : List P) : Prop :=
  ∃ pre a b post, xs = pre ++ a :: b :: post ∧ Bounded M (f a + f b)

private theorem no_tail {M : Nat} {f : P → Int} {x : P} {xs : List P}
    (none : ¬ Mergeable M f (x :: xs)) : ¬ Mergeable M f xs := by
  rintro ⟨pre,a,b,post,rfl,small⟩
  exact none ⟨x :: pre,a,b,post,rfl,small⟩

private theorem same_sign {M : Nat} {f : P → Int} (bd : ∀ x, Bounded M (f x)) (a : P) (xs : List P)
    (none : ¬ Mergeable M f (a :: xs)) : ∀ x ∈ xs, (0 ≤ f x ↔ 0 ≤ f a) := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    have notBound : ¬ Bounded M (f a + f b) := fun h => none ⟨[],a,b,bs,rfl,h⟩
    rcases bd a with ⟨al,au⟩
    rcases bd b with ⟨bl,bu⟩
    unfold Bounded at notBound
    have agree : 0 ≤ f b ↔ 0 ≤ f a := by omega
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · exact agree
    · exact (ih b (no_tail none) x later).trans agree

private theorem sum_sign (f : P → Int) (xs : List P) :
    ((∀ x ∈ xs, 0 ≤ f x) → 0 ≤ (xs.map f).sum) ∧
    ((∀ x ∈ xs, f x ≤ 0) → (xs.map f).sum ≤ 0) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    constructor
    · intro h; have hh := h a (by simp)
      have ht := ih.1 (fun x hx => h x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons]; omega
    · intro h; have hh := h a (by simp)
      have ht := ih.2 (fun x hx => h x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons]; omega

theorem adjacent_bounded (M : Nat) (f : P → Int) (bd : ∀ x, Bounded M (f x)) (a b : P) (xs : List P)
    (total : Bounded M (((a :: b :: xs).map f).sum)) : Mergeable M f (a :: b :: xs) := by
  apply Classical.byContradiction
  intro none
  have bad : ¬ Bounded M (f a + f b) := fun h => none ⟨[],a,b,xs,rfl,h⟩
  have agree := same_sign bd a (b :: xs) none
  have agreeB := agree b (by simp)
  simp only [List.map_cons,List.sum_cons,Bounded] at total
  unfold Bounded at bad
  by_cases positive : 0 ≤ f a
  · have all := (sum_sign f xs).1 (fun x hx => (agree x (by simp [hx])).2 positive)
    omega
  · have all := (sum_sign f xs).2 (fun x hx => by
      have eq := agree x (by simp [hx]); omega)
    omega

abbrev Index (M : Nat) := Fin (2 * M + 1)
def amount {M : Nat} (k : Index M) : Int := (k.val : Int) - M

theorem amount_bounded {M : Nat} (k : Index M) : Bounded M (amount k) := by
  have h := k.isLt
  unfold Bounded amount
  omega

def index (M : Nat) (z : Int) (small : Bounded M z) : Index M :=
  ⟨(z + M).toNat, by unfold Bounded at small; omega⟩

@[simp] theorem amount_index (M : Nat) (z : Int) (small : Bounded M z) : amount (index M z small) = z := by
  unfold Bounded at small
  unfold amount index
  simp only
  omega

@[simp] theorem index_amount {M : Nat} (k : Index M) (h : Bounded M (amount k)) : index M (amount k) h = k := by
  apply Fin.ext; simp [index,amount]

structure Summary (S : Type) (M : Nat) where
  src : S
  sum : Index M
  dst : S

abbrev Edge (S X : Type) := S → Int → Option X → S → Prop

inductive Walk (edges : Edge S X) : S → Int → List X → S → Prop where
  | nil (p) : Walk edges p 0 [] p
  | cons (arc : edges p z a q) (tail : Walk edges q k w r) :
      Walk edges p (z + k) (a.toList ++ w) r

theorem Walk.append {edges : Edge S X} {p q r : S} {a b : Int} {u v : List X}
    (l : Walk edges p a u q) (right : Walk edges q b v r) : Walk edges p (a+b) (u++v) r := by
  induction l with
  | nil => simpa using right
  | cons arc _ ih => simpa [Int.add_assoc,List.append_assoc] using Walk.cons arc (ih right)

inductive WeightedRules (edge : Edge S X) (M : Nat) : Rules X (Summary S M) where
  | empty (zero : amount i = 0) : WeightedRules edge M ⟨p,i,p⟩ .empty
  | silent (arc : edge p (amount i) none q) : WeightedRules edge M ⟨p,i,q⟩ .empty
  | read (arc : edge p (amount i) (some x) q) : WeightedRules edge M ⟨p,i,q⟩ (.letter x)
  | join (val : amount i + amount j = amount k) :
      WeightedRules edge M ⟨p,k,r⟩ (.pair ⟨p,i,q⟩ ⟨q,j,r⟩)

theorem weighted_sound {edge : Edge S X} {M : Nat} {n : Summary S M} {w : List X}
    (tree : Tree (WeightedRules edge M) n w) : Walk edge n.src (amount n.sum) w n.dst := by
  induction tree with
  | empty r =>
    cases r with
    | empty zero => simpa [zero] using Walk.nil (edges := edge) _
    | silent arc => simpa using Walk.cons arc (Walk.nil _)
  | letter r => cases r with | read arc => simpa using Walk.cons arc (Walk.nil _)
  | pair r _ _ left right =>
    cases r with
    | join val => simpa only [val] using left.append right
  | unit r => cases r
  | triple r => cases r

structure Tile (S X : Type) (M : Nat) where
  tag : Summary S M
  text : List X

inductive Tiling (edge : Edge S X) (M : Nat) : S → List (Tile S X M) → S → Prop where
  | nil (p) : Tiling edge M p [] p
  | cons (d : Tree (WeightedRules edge M) ⟨p,k,q⟩ w) (tail : Tiling edge M q xs r) :
      Tiling edge M p (⟨⟨p,k,q⟩, w⟩ :: xs) r

def grade {M : Nat} (t : Tile S X M) := amount t.tag.sum

def merged {M : Nat} (x y : Tile S X M) (h : Bounded M (grade x + grade y)) : Tile S X M :=
  ⟨⟨x.tag.src,index M (grade x + grade y) h,y.tag.dst⟩, x.text ++ y.text⟩

private theorem contract {M : Nat} {edge : Edge S X} (pre : List (Tile S X M)) (a b : Tile S X M)
    (post : List (Tile S X M)) (ok : Bounded M (grade a + grade b)) {p q : S}
    (chain : Tiling edge M p (pre ++ a :: b :: post) q) :
    Tiling edge M p (pre ++ merged a b ok :: post) q := by
  induction pre generalizing p with
  | nil =>
    cases chain with
    | cons d rest =>
      cases rest with
      | cons e rest =>
        exact .cons (.pair (.join (by simp [grade])) d e) rest
  | cons x xs ih =>
    cases chain with
    | cons first rest => exact .cons first (ih rest)

private theorem complete_tiles {edge : Edge S X} {M : Nat} (xs : List (Tile S X M)) {p q : S}
    (chain : Tiling edge M p xs q) (bd : Bounded M (xs.map grade).sum) :
    Tree (WeightedRules edge M) ⟨p,index M _ bd,q⟩ (xs.flatMap Tile.text) := by
  match xs with
  | [] =>
    cases chain
    exact .empty (.empty (by simp))
  | [a] =>
    cases chain with
    | cons first rest =>
      cases rest
      simpa [grade] using first
  | a :: b :: tail =>
    obtain ⟨pre,x,y,post,eq,ok⟩ := adjacent_bounded M (grade (S := S) (X := X))
      (fun t => amount_bounded t.tag.sum) a b tail bd
    let zs := pre ++ merged x y ok :: post
    have sc : Tiling edge M p zs q := contract pre x y post ok (eq ▸ chain)
    have gradeEq : (zs.map grade).sum = ((a::b::tail).map grade).sum := by
      rw [eq]; simp [zs,merged,grade,Int.add_assoc]
    have textEq : zs.flatMap Tile.text = (a::b::tail).flatMap Tile.text := by
      rw [eq]; simp [zs,merged,List.append_assoc]
    have short := complete_tiles zs sc (gradeEq ▸ bd)
    simpa only [gradeEq,textEq] using short
termination_by xs.length
decreasing_by
  have lengths := congrArg List.length eq
  simp only [List.length_cons,List.length_append] at lengths
  simp only [List.length_append,List.length_cons]
  omega



private theorem walk_tiles {edge : Edge S X} (M : Nat) (small : ∀ p z a q, edge p z a q → Bounded M z)
    (d : Walk edge p z w q) :
    ∃ tiles : List (Tile S X M), Tiling edge M p tiles q ∧ (tiles.map grade).sum = z ∧
      tiles.flatMap Tile.text = w := by
  induction d with
  | nil p => exact ⟨[], .nil p, by simp, rfl⟩
  | @cons p z a mid k word q arc rest ih =>
    obtain ⟨tiles, chain, ht, hw⟩ := ih
    let i := index M z (small _ _ _ _ arc)
    have defI : amount i = z := amount_index .. 
    let t : Tile S X M := ⟨⟨p,i,mid⟩,a.toList⟩
    have tree : Tree (WeightedRules edge M) t.tag t.text := by
      cases a with
      | none => exact .empty (.silent (defI ▸ arc))
      | some a => exact .letter (.read (defI ▸ arc))
    exact ⟨t::tiles, .cons tree chain, by simp [t,grade,defI,ht], by simp [t,hw]⟩

theorem weighted_iff {edge : Edge S X} {M : Nat} (small : ∀ p z a q, edge p z a q → Bounded M z)
    (n : Summary S M) (w : List X) :
    Tree (WeightedRules edge M) n w ↔ Walk edge n.src (amount n.sum) w n.dst := by
  constructor
  · exact weighted_sound
  · intro run
    obtain ⟨tiles, chain, eq, rfl⟩ := walk_tiles M small run
    have d := complete_tiles tiles chain (eq ▸ amount_bounded n.sum)
    cases n; simpa [eq] using d

theorem grammar_cfl {rules : Rules X S} {start : S} (states : List S) (all : ∀ s, s ∈ states) :
    IsContextFree (Tree rules start) := by
  classical
  let enc (s : S) : Fin states.length := ⟨states.idxOf s,List.idxOf_lt_length_of_mem (all s)⟩
  let dec (i : Fin states.length) := states[i]
  have sec (s) : dec (enc s) = s := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all s))
  refine ⟨_, pull rules dec,enc start,fun w => ?_⟩
  exact ⟨fun h => by simpa only [sec] using tree_decode h, fun h => tree_encode sec h⟩

/-- Edge weights are any bounded integers. No subdivision or language
closure theorem is used. The start is a prescribed bounded total. -/
theorem weighted_cfl {edge : Edge S X} (states : List S) (all : ∀ s, s ∈ states) (M : Nat)
    (small : ∀ p z a q, edge p z a q → Bounded M z) (p q : S) (z : Int) (goal : Bounded M z) :
    IsContextFree (fun w => Walk edge p z w q) := by
  let tags : List (Summary S M) := states.flatMap fun p => (List.finRange (2*M+1)).flatMap fun k =>
    states.map fun q => ⟨p,k,q⟩
  have cover (n : Summary S M) : n ∈ tags := by cases n; simp [tags,List.mem_flatMap,all]
  let n : Summary S M := ⟨p,index M z goal,q⟩
  obtain ⟨width,r,start,spec⟩ := grammar_cfl (rules := WeightedRules edge M) (start := n) tags cover
  refine ⟨width,r,start,fun w => (spec w).trans ?_⟩
  simpa [n] using weighted_iff small n w

end TreeAdjoiningLanguages.CyclicPathGrammar
