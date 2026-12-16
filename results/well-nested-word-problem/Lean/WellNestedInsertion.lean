import SimpleLoopCover

/-! Finite linear MCFG schemas for the iterated insertion closure. A literal
occurrence is represented by a private rank-one child emitting its letter. -/
namespace WellNestedWordProblem.WellNestedInsertion
open WellNestedWordProblem.SimpleLoopCover (InsertHull)

abbrev Word (T : Type) := List T
abbrev Tuple (T : Type) := Nat → Word T

inductive Slot (N T : Type)
  | name (n : N)
  | literal (t : T)
  deriving DecidableEq

structure Rule (N T : Type) where
  head : N
  n : Nat
  child : Fin n → Slot N T
  output : List (List (Fin n × Nat))

def Rule.refs (π : Rule N T) (i : Nat) := π.output.getD i []
def Rule.eval (π : Rule N T) (args : Fin π.n → Tuple T) : Tuple T :=
  fun i => (π.refs i).flatMap fun ref => args ref.1 ref.2

/-- Each variable occurs at most once, both within and across components. -/
def Rule.Linear (π : Rule N T) : Prop :=
  (∀ i, (π.refs i).Nodup) ∧ ∀ i j, i ≠ j → ∀ a ∈ π.refs i, a ∉ π.refs j

def single (w : Word T) : Tuple T
  | 0 => w
  | _ + 1 => []

def put (x : Tuple T) (i : Nat) (w : Word T) : Tuple T :=
  fun j => if j = i then w else x j

private theorem put_zero (w v : Word T) : put (single w) 0 v = single v := by
  funext i
  cases i <;> rfl

inductive Raw (rules : List (Rule N T)) : Slot N T → Tuple T → Prop where
  | literal (t : T) : Raw rules (.literal t) (single [t])
  | prod (π : Rule N T) (mem : π ∈ rules) (args : Fin π.n → Tuple T)
      (children : ∀ i, Raw rules (π.child i) (args i)) : Raw rules (.name π.head) (π.eval args)

def RawLanguage (rules : List (Rule N T)) (start : N) (w : Word T) : Prop :=
  ∃ xs, Raw rules (.name start) xs ∧ xs 0 = w

/-- `none` is the new unary symbol D. Old literal slots become unary
nonterminals, with production `Token_a(a z) ← D(z)`. -/
inductive Filled (rules : List (Rule N T)) (start : N) : Option (Slot N T) → Tuple T → Prop where
  | nil : Filled rules start none (single [])
  | cat {u v} : Filled rules start none (single u) → Filled rules start none (single v) →
      Filled rules start none (single (u ++ v))
  | root {xs} : Filled rules start (some (.name start)) xs → Filled rules start none (single (xs 0))
  | literal (t : T) {w} : Filled rules start none (single w) →
      Filled rules start (some (.literal t)) (single (t :: w))
  | prod (π : Rule N T) (mem : π ∈ rules) (args : Fin π.n → Tuple T)
      (children : ∀ i, Filled rules start (some (π.child i)) (args i)) :
      Filled rules start (some (.name π.head)) (π.eval args)

private theorem Raw.fill {rules : List (Rule N T)} (h : Raw rules s xs) (start : N) :
    Filled rules start (some s) xs := by
  induction h with
  | literal t => exact .literal t .nil
  | prod π hm args _ ih => exact .prod π hm args ih

private inductive After (z : Word T) : Word T → Word T → Prop where
  | hit {t : T} {v} : After z (t :: v) (t :: (z ++ v))
  | pass {t : T} {u v} : After z u v → After z (t :: u) (t :: v)

private theorem After.split (l s : Word T) (h : After z (l ++ s) out) :
    (∃ l', After z l l' ∧ out = l' ++ s) ∨ (∃ s', After z s s' ∧ out = l ++ s') := by
  induction l generalizing out with
  | nil => exact .inr ⟨_,h,rfl⟩
  | cons t l ih =>
    cases h with
    | hit => exact .inl ⟨t :: (z ++ l), .hit, by simp [List.append_assoc]⟩
    | pass h =>
      rcases ih h with ⟨l',h',rfl⟩ | ⟨s',h',rfl⟩
      · exact .inl ⟨t :: l', .pass h',rfl⟩
      · exact .inr ⟨s',h',rfl⟩

private theorem After.focus {A : Type} (args : A → Word T) (refs : List A)
    (h : After z (refs.flatMap args) out) :
    ∃ p x s w, refs = p ++ x :: s ∧ After z (args x) w ∧
      out = p.flatMap args ++ w ++ s.flatMap args := by
  induction refs generalizing out with
  | nil => cases h
  | cons x xs ih =>
    rcases h.split (args x) (xs.flatMap args) with ⟨w,ed,rfl⟩ | ⟨w,ed,rfl⟩
    · exact ⟨[],x,xs,w,rfl,ed,rfl⟩
    · obtain ⟨p,a,s,w',rfl,ed',rfl⟩ := ih ed
      exact ⟨x :: p,a,s,w',rfl,ed', by simp [List.append_assoc]⟩

private def updateArgs {π : Rule N T} (args : Fin π.n → Tuple T) (x : Fin π.n × Nat)
    (w : Word T) : Fin π.n → Tuple T :=
  fun i => if i = x.1 then put (args i) x.2 w else args i

private theorem update_value {π : Rule N T} (args : Fin π.n → Tuple T)
    (x y : Fin π.n × Nat) (w : Word T) :
    updateArgs args x w y.1 y.2 = if y = x then w else args y.1 y.2 := by
  rcases x with ⟨i,k⟩
  rcases y with ⟨j,l⟩
  by_cases a : j = i <;> by_cases b : l = k <;> simp [updateArgs,put,a,b]

private theorem unchanged {π : Rule N T} (args : Fin π.n → Tuple T) (x : Fin π.n × Nat)
    (w : Word T) (refs : List (Fin π.n × Nat)) (hn : x ∉ refs) :
    (refs.flatMap fun t => updateArgs args x w t.1 t.2) =
      refs.flatMap fun t => args t.1 t.2 := by
  induction refs with
  | nil => rfl
  | cons t refs ih =>
    simp only [List.mem_cons,not_or] at hn
    simp only [List.flatMap_cons,ih hn.2]
    rw [update_value]
    simp [Ne.symm hn.1]

private theorem eval_update {π : Rule N T} (lin : π.Linear)
    (args : Fin π.n → Tuple T) (i : Nat) (p s : List (Fin π.n × Nat))
    (x : Fin π.n × Nat) (w : Word T) (e : π.refs i = p ++ x :: s) :
    π.eval (updateArgs args x w) = put (π.eval args) i
      (p.flatMap (fun a => args a.1 a.2) ++ w ++ s.flatMap (fun a => args a.1 a.2)) := by
  funext j
  by_cases h : j = i
  · subst j
    have nd := lin.1 i
    rw [e,List.nodup_append] at nd
    have hp : x ∉ p := fun hx => nd.2.2 _ hx _ (by simp) rfl
    have hs : x ∉ s := (List.nodup_cons.mp nd.2.1).1
    simp only [put,Rule.eval,e,List.flatMap_append,List.flatMap_cons]
    rw [unchanged args x w p hp, unchanged args x w s hs, update_value args x x]
    simp [List.append_assoc]
  · have hj := lin.2 i j (Ne.symm h) x (by rw [e]; simp)
    simpa [put,h,Rule.eval] using unchanged args x w (π.refs j) hj

private theorem Filled.after {rules : List (Rule N T)} (linear : ∀ π ∈ rules, Rule.Linear π)
    (added : Filled rules start none (single z)) (base : Filled rules start tag xs) :
    ∀ i w, After z (xs i) w → Filled rules start tag (put xs i w) := by
  induction base with
  | nil =>
    intro i w ed
    cases i <;> cases ed
  | @cat u v hu hv ihu ihv =>
    intro i w ed
    cases i with
    | succ i => cases ed
    | zero =>
      rw [put_zero]
      rcases ed.split u v with ⟨u',up,rfl⟩ | ⟨v',vp,rfl⟩
      · exact .cat (put_zero _ _ ▸ ihu 0 u' up) hv
      · exact .cat hu (put_zero _ _ ▸ ihv 0 v' vp)
  | @root xs h ih =>
    intro i w ed
    cases i with
    | succ i => cases ed
    | zero =>
      rw [put_zero]
      exact .root (ih 0 w ed)
  | @literal t u hu ih =>
    intro i w ed
    cases i with
    | succ i => cases ed
    | zero =>
      rw [put_zero]
      cases ed with
      | hit => exact .literal t (.cat added hu)
      | pass inside => exact .literal t (put_zero _ _ ▸ ih 0 _ inside)
  | prod π hm args trees ih =>
    intro i w ed
    obtain ⟨p,x,s,v,ep,hv,rfl⟩ :=
      ed.focus (fun x : Fin π.n × Nat => args x.1 x.2) (π.refs i)
    rw [← eval_update (linear π hm) args i p s x v ep]
    apply Filled.prod π hm
    intro j
    by_cases hj : j = x.1
    · subst j
      simpa [updateArgs] using ih x.1 x.2 v hv
    · simpa [updateArgs,hj] using trees j

private theorem after_cut {p q z : Word T} (nonempty : p ≠ []) :
    After z (p ++ q) (p ++ z ++ q) := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => exact .hit
    | cons b s => exact .pass (ih (by simp))

theorem filled_insert {rules : List (Rule N T)} (linear : ∀ π ∈ rules, Rule.Linear π)
    (base : Filled rules start none (single (p ++ q))) (added : Filled rules start none (single z)) :
    Filled rules start none (single (p ++ z ++ q)) := by
  by_cases empty : p = []
  · subst p
    exact .cat added base
  · simpa [put_zero] using Filled.after linear added base 0 _ (after_cut empty)

theorem hull_to_filled {rules : List (Rule N T)} (linear : ∀ π ∈ rules, Rule.Linear π)
    (h : InsertHull (RawLanguage rules start) w) :
    Filled rules start none (single w) := by
  induction h with
  | nil => exact .nil
  | base h =>
    obtain ⟨xs,h,rfl⟩ := h
    exact .root (h.fill start)
  | insert _ _ ih jh => exact filled_insert linear ih jh

/-- The letters of the first word are preserved and each can be followed by
an independent word from L. There is no gap before its first letter. -/
private inductive Gaps (L : Word T → Prop) : Word T → Word T → Prop where
  | nil : Gaps L [] []
  | cons {a : T} {z u v} : L z → Gaps L u v → Gaps L (a :: u) (a :: (z ++ v))

private theorem Gaps.append (h : Gaps L u v) (h' : Gaps L u' v') :
    Gaps L (u ++ u') (v ++ v') := by
  induction h with
  | nil => exact h'
  | cons hz _ ih => simpa [List.append_assoc] using Gaps.cons hz ih

private theorem gap_map (refs : List A) {f g : A → Word T}
    (h : ∀ a, Gaps L (f a) (g a)) : Gaps L (refs.flatMap f) (refs.flatMap g) := by
  induction refs with
  | nil => exact .nil
  | cons a _ ih => exact (h a).append ih

private theorem Gaps.hull {L : Word T → Prop} (h : Gaps (InsertHull L) u v)
    (p q : Word T) (base : InsertHull L (p ++ u ++ q)) : InsertHull L (p ++ v ++ q) := by
  induction h generalizing p q with
  | nil => exact base
  | @cons a z u v hz _ ih =>
    have first : InsertHull L ((p ++ [a]) ++ (u ++ q)) := by
      simpa [List.append_assoc] using base
    have next := InsertHull.insert first hz
    have out := ih (p ++ [a] ++ z) q (by simpa [List.append_assoc] using next)
    simpa [List.append_assoc] using out

private def Sound (rules : List (Rule N T)) (start : N) : Option (Slot N T) → Tuple T → Prop
  | none, xs => InsertHull (RawLanguage rules start) (xs 0)
  | some s, xs => ∃ raw, Raw rules s raw ∧ ∀ j, Gaps (InsertHull (RawLanguage rules start)) (raw j) (xs j)

private theorem Filled.sound {rules : List (Rule N T)} (h : Filled rules start tag xs) :
    Sound rules start tag xs := by
  induction h with
  | nil => exact .nil
  | @cat u v _ _ ih jh =>
    change InsertHull (RawLanguage rules start) u at ih
    change InsertHull (RawLanguage rules start) v at jh
    have both := InsertHull.insert (p := u) (q := []) (u := v) (by simpa using ih) jh
    simpa [Sound,single] using both
  | @root xs _ ih =>
    obtain ⟨raw,d,deco⟩ := ih
    have hw : RawLanguage rules start (raw 0) := ⟨raw,d,rfl⟩
    have base : InsertHull (RawLanguage rules start) ([] ++ raw 0 ++ []) := by simpa using InsertHull.base hw
    simpa [Sound,single] using (deco 0).hull [] [] base
  | @literal t u _ ih =>
    refine ⟨single [t], .literal t,?_⟩
    intro i
    cases i with
    | zero =>
      change InsertHull (RawLanguage rules start) u at ih
      simpa [single] using Gaps.cons (a := t) ih Gaps.nil
    | succ i => exact .nil
  | prod π hm args _ ih =>
    classical
    let raw := fun i => Classical.choose (ih i)
    have spec := fun i => Classical.choose_spec (ih i)
    refine ⟨π.eval raw, .prod π hm raw (fun i => (spec i).1), ?_⟩
    intro k
    exact gap_map (π.refs k) fun x => (spec x.1).2 x.2

theorem filled_iff_hull {rules : List (Rule N T)} (linear : ∀ π ∈ rules, Rule.Linear π)
    (w : Word T) : Filled rules start none (single w) ↔ InsertHull (RawLanguage rules start) w :=
  ⟨fun h => h.sound, hull_to_filled linear⟩

abbrev New (N T : Type) := Option (Slot N T)

def copyRule (π : Rule N T) : Rule (New N T) T where
  head := some (.name π.head)
  n := π.n
  child i := .name (some (π.child i))
  output := π.output

abbrev emptyRule (h : N) : Rule N T where
  head := h
  n := 0
  child := Fin.elim0
  output := [[]]

abbrev unaryRule (h : N) (s : Slot N T) : Rule N T where
  head := h
  n := 1
  child := fun _ => s
  output := [[(0,0)]]

abbrev pairRule (h : N) (s t : Slot N T) : Rule N T where
  head := h
  n := 2
  child i := if i = 0 then s else t
  output := [[(0,0),(1,0)]]

abbrev tokenRule (a : T) : Rule (New N T) T :=
  pairRule (some (.literal a)) (.literal a) (.name none)

def expanded (rules : List (Rule N T)) (start : N) (alphabet : List T) :
    List (Rule (New N T) T) :=
  rules.map copyRule ++ alphabet.map tokenRule ++
    [emptyRule none, pairRule none (.name none) (.name none),
     unaryRule none (.name (some (.name start)))]

private theorem empty_eval (h : N) (args : Fin 0 → Tuple T) :
    (emptyRule h).eval args = single [] := by
  funext i
  cases i <;> rfl

private theorem unary_eval (h : N) (s : Slot N T) (args : Fin 1 → Tuple T) :
    (unaryRule h s).eval args = single (args 0 0) := by
  funext i
  cases i with
  | zero => simp [Rule.eval,Rule.refs,unaryRule,single]
  | succ i => rfl

private theorem pair_eval (h : N) (s t : Slot N T) (args : Fin 2 → Tuple T) :
    (pairRule h s t).eval args = single (args 0 0 ++ args 1 0) := by
  funext i
  cases i with
  | zero => simp [Rule.eval,Rule.refs,pairRule,single]
  | succ i => rfl

private theorem raw_pair {rs : List (Rule N T)} (mem : pairRule h s t ∈ rs)
    (h₁ : Raw rs s x) (h₂ : Raw rs t y) : Raw rs (.name h) (single (x 0 ++ y 0)) := by
  let args : Fin 2 → Tuple T := fun i => if i = 0 then x else y
  have children : ∀ i, Raw rs ((pairRule h s t).child i) (args i) := by
    intro i
    by_cases e : i = 0
    · simpa [pairRule,args,e] using h₁
    · simpa [pairRule,args,e] using h₂
  have tree := Raw.prod _ mem args children
  rw [pair_eval] at tree
  exact tree

private theorem Filled.to_raw {rules : List (Rule N T)} (alphabet : List T) (all : ∀ t, t ∈ alphabet)
    (h : Filled rules start tag xs) : Raw (expanded rules start alphabet) (.name tag) xs := by
  induction h with
  | nil =>
    have mem : emptyRule none ∈ expanded rules start alphabet := by simp [expanded]
    have tree := Raw.prod _ mem (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    rw [empty_eval] at tree
    exact tree
  | cat _ _ ih jh => exact raw_pair (by simp [expanded]) ih jh
  | @root xs _ ih =>
    let s : Slot (New N T) T := .name (some (.name start))
    have mem : unaryRule none s ∈ expanded rules start alphabet := by simp [expanded,s]
    have tree := Raw.prod _ mem (fun _ => xs) (fun _ => ih)
    rw [unary_eval] at tree
    exact tree
  | @literal t w _ ih =>
    have mem : tokenRule t ∈ expanded rules start alphabet := by
      unfold expanded
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t,all _,rfl⟩))
    exact raw_pair mem (Raw.literal t) ih
  | prod π hm args _ ih =>
    have mem : copyRule π ∈ expanded rules start alphabet := by
      unfold expanded
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨π,hm,rfl⟩))
    exact Raw.prod _ mem args ih

private def Meaning (rules : List (Rule N T)) (start : N) : Slot (New N T) T → Tuple T → Prop
  | .literal t, xs => xs = single [t]
  | .name tag, xs => Filled rules start tag xs

private theorem Filled.hole_single (h : Filled rules start none xs) : xs = single (xs 0) := by
  cases h <;> rfl

private theorem raw_meaning {rules : List (Rule N T)} {start : N} {alphabet : List T}
    (h : Raw (expanded rules start alphabet) slot xs) : Meaning rules start slot xs := by
  induction h with
  | literal _ => rfl
  | prod π hm args _ ih =>
    simp only [expanded,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with ((⟨p, hp, rfl⟩ | ⟨t, _, rfl⟩) | rfl | rfl | rfl)
    · exact .prod p hp args ih
    · change Filled rules start (some (.literal t)) ((pairRule _ _ _).eval args)
      rw [pair_eval]
      have literal : args 0 = single [t] := ih 0
      have hole : Filled rules start none (args 1) := ih 1
      rw [literal]
      exact .literal t (hole.hole_single ▸ hole)
    · change Filled rules start none ((emptyRule _).eval args)
      rw [empty_eval]
      exact .nil
    · change Filled rules start none ((pairRule _ _ _).eval args)
      rw [pair_eval]
      have l : Filled rules start none (args 0) := ih 0
      have r : Filled rules start none (args 1) := ih 1
      exact .cat (l.hole_single ▸ l) (r.hole_single ▸ r)
    · change Filled rules start none ((unaryRule _ _).eval args)
      rw [unary_eval]
      exact .root (ih 0)

theorem expanded_language {rules : List (Rule N T)} (linear : ∀ π ∈ rules, Rule.Linear π)
    (alphabet : List T) (all : ∀ t, t ∈ alphabet) (w : Word T) :
    RawLanguage (expanded rules start alphabet) none w ↔ InsertHull (RawLanguage rules start) w := by
  constructor
  · rintro ⟨xs,h,rfl⟩
    have hf : Filled rules start none xs := raw_meaning h
    exact hf.sound
  · intro h
    exact ⟨single w,(hull_to_filled linear h).to_raw alphabet all,rfl⟩

def slotRank (rank : N → Nat) : Slot N T → Nat
  | .literal _ => 1
  | .name n => rank n

def newRank (rank : N → Nat) : New N T → Nat
  | none => 1
  | some s => slotRank rank s

def Rule.components (π : Rule N T) (i : Fin π.n) : List Nat :=
  π.output.flatten.filterMap fun a => if a.1 = i then some a.2 else none

def Rule.trace (π : Rule N T) : List (Fin π.n) := π.output.flatten.map Prod.fst

/-- The projection for each child is precisely 0,...,arity-1. Thus the check
includes the non-deleting, non-permuting convention of Yuyama, Definition 2.2. -/
structure Rule.WellNested (rank : N → Nat) (π : Rule N T) : Prop where
  length : π.output.length = rank π.head
  linear : π.Linear
  order : ∀ i, π.components i = List.range (slotRank rank (π.child i))
  noncrossing : ∀ a b, a ≠ b → ¬ [a,b,a,b].Sublist π.trace

private theorem short_noncross (xs : List A) (len : xs.length < 4) (a b : A) :
    ¬ [a,b,a,b].Sublist xs := by
  intro h
  have l := h.length_le
  simp at l
  omega

private theorem linear_one (row : List (Fin n × Nat)) (h : row.Nodup) (s : N)
    (kids : Fin n → Slot N T) : (Rule.mk s n kids [row]).Linear := by
  constructor
  · intro i
    cases i with
    | zero => exact h
    | succ i => exact List.Pairwise.nil
  · intro i j diff a hi
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (diff rfl)
      | succ j => exact List.not_mem_nil
    | succ i => exact False.elim (List.not_mem_nil hi)

private theorem empty_well (rank : N → Nat) (h : N) (hh : rank h = 1) :
    (emptyRule (T := T) h).WellNested rank := by
  constructor
  · exact hh.symm
  · exact linear_one [] (by simp) _ _
  · intro i; exact i.elim0
  · intro a; exact a.elim0

private theorem unary_well (rank : N → Nat) (h : N) (s : Slot N T)
    (hh : rank h = 1) (hs : slotRank rank s = 1) : (unaryRule h s).WellNested rank := by
  constructor
  · exact hh.symm
  · exact linear_one _ (by decide) _ _
  · intro i
    change Fin 1 at i
    have e : i = (0 : Fin 1) := by omega
    subst i
    simp [Rule.components,unaryRule,hs]
  · intro a b _
    exact short_noncross _ (by change 1 < 4; decide) a b

private theorem pair_well (rank : N → Nat) (h : N) (s t : Slot N T)
    (hh : rank h = 1) (hs : slotRank rank s = 1) (ht : slotRank rank t = 1) :
    (pairRule h s t).WellNested rank := by
  constructor
  · exact hh.symm
  · exact linear_one _ (by decide) _ _
  · intro i
    change Fin 2 at i
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl | rfl <;> simp [Rule.components,pairRule,hs,ht]
  · intro a b _
    exact short_noncross _ (by change 2 < 4; decide) a b

theorem expanded_well_nested {rules : List (Rule N T)} (rank : N → Nat) (start : N)
    (unit : rank start = 1) (sound : ∀ π ∈ rules, Rule.WellNested rank π)
    (alphabet : List T) : ∀ π ∈ expanded rules start alphabet, Rule.WellNested (newRank rank) π := by
  intro π mem
  simp only [expanded,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((⟨p,hp,rfl⟩ | ⟨t,_,rfl⟩) | rfl | rfl | rfl)
  · have h := sound p hp
    exact ⟨h.length,h.linear,h.order,h.noncrossing⟩
  · exact pair_well _ _ _ _ rfl rfl rfl
  · exact empty_well _ _ rfl
  · exact pair_well _ _ _ _ rfl rfl rfl
  · exact unary_well _ _ _ rfl unit

def names (old : List N) (alphabet : List T) : List (New N T) :=
  none :: (old.map (fun n => some (.name n))) ++ (alphabet.map (fun t => some (.literal t)))

theorem names_complete (old : List N) (allOld : ∀ n, n ∈ old) (alphabet : List T)
    (allLetters : ∀ t, t ∈ alphabet) : ∀ n, n ∈ names old alphabet := by
  intro n
  cases n with
  | none => simp [names]
  | some s =>
    cases s with
    | name n => simp [names,allOld]
    | literal t => simp [names,allLetters]

theorem fanout_bound (rank : N → Nat) (kpos : 0 < k) (bounded : ∀ n, rank n ≤ k)
    (n : New N T) : newRank rank n ≤ k := by
  cases n with
  | none => exact kpos
  | some s =>
    cases s with
    | literal t => exact kpos
    | name n => exact bounded n

theorem word_problem_cover {G : Type} [MullerSchupp.GroupComparisons.GroupLaw G] (ev : T → G)
    {rules : List (Rule N T)} (rank : N → Nat) (wf : ∀ π ∈ rules, Rule.WellNested rank π)
    (alphabet : List T) (all : ∀ t, t ∈ alphabet)
    (sound : ∀ w, RawLanguage rules start w → MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one)
    (covers : ∀ w, WellNestedWordProblem.SimpleLoopCover.Primitive ev w → RawLanguage rules start w) (w : Word T) :
    RawLanguage (expanded rules start alphabet) none w ↔
      MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one := by
  rw [expanded_language (fun π h => (wf π h).linear) alphabet all, WellNestedWordProblem.SimpleLoopCover.hull_iff ev sound covers]

/-- Finite alphabets and finite nonterminal sets are witnessed by explicit
surjective lists; duplicated names do not change the generated language. -/
def HasWellNested (k : Nat) (L : Word T → Prop) : Prop :=
  ∃ (N : Type) (symbols : List N) (alphabet : List T) (rules : List (Rule N T))
    (rank : N → Nat) (start : N),
    (∀ n, n ∈ symbols) ∧ (∀ a, a ∈ alphabet) ∧
    (∀ n, 0 < rank n ∧ rank n ≤ k) ∧ rank start = 1 ∧
    (∀ π ∈ rules, Rule.WellNested rank π) ∧ ∀ w, RawLanguage rules start w ↔ L w

theorem insert_hull_well_nested {L : Word T → Prop} (h : HasWellNested k L) :
    HasWellNested k (InsertHull L) := by
  obtain ⟨N,syms,alpha,rs,rank,start,hns,ha,bounds,unit,wf,lang⟩ := h
  have kpos : 0 < k := Nat.lt_of_lt_of_le (bounds start).1 (bounds start).2
  refine ⟨New N T,names syms alpha,alpha,expanded rs start alpha,newRank rank,none,
    names_complete syms hns alpha ha,ha,?_,rfl,expanded_well_nested rank start unit wf alpha,?_⟩
  · intro n
    refine ⟨?_,fanout_bound rank kpos (fun a => (bounds a).2) n⟩
    cases n with
    | none => exact Nat.zero_lt_one
    | some s =>
      cases s with
      | name n => exact (bounds n).1
      | literal t => exact Nat.zero_lt_one
  · have eq : RawLanguage rs start = L := funext fun w => propext (lang w)
    intro w
    rw [expanded_language (fun π hp => (wf π hp).linear) alpha ha,eq]

theorem well_nested_of_simple_cover {G : Type} [MullerSchupp.GroupComparisons.GroupLaw G] (ev : T → G)
    {L : Word T → Prop} (h : HasWellNested k L)
    (sound : ∀ w, L w → MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one)
    (covers : ∀ w, WellNestedWordProblem.SimpleLoopCover.Primitive ev w → L w) :
    HasWellNested k (fun w => MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one) := by
  have eq : InsertHull L = (fun w => MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one) :=
    funext fun w => propext (WellNestedWordProblem.SimpleLoopCover.hull_iff ev sound covers w)
  exact eq ▸ insert_hull_well_nested h

end WellNestedWordProblem.WellNestedInsertion
