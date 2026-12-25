import Mcflwn.Trees
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! A finite linear grammar for the erroneous block strings. Its single active
nonterminal also serves as the working symbol for the deterministic tables. -/
namespace Mcflwn.Linear

open Letter Block

inductive State
  | root | pre | post
  | pair (opening left : Bool)
  | extra (opening left : Bool)
  | single (opening : Bool)
  | tail
  deriving DecidableEq

instance : Fintype State := Fintype.ofSurjective
  (fun x : Fin 4 ⊕ (Bool × Bool) ⊕ (Bool × Bool) ⊕ Bool =>
    match x with
    | .inl 0 => .root
    | .inl 1 => .pre
    | .inl 2 => .post
    | .inl _ => .tail
    | .inr (.inl (s,d)) => .pair s d
    | .inr (.inr (.inl (s,d))) => .extra s d
    | .inr (.inr (.inr s)) => .single s)
  (by
    intro x
    cases x
    · exact ⟨.inl 0,rfl⟩
    · exact ⟨.inl 1,rfl⟩
    · exact ⟨.inl 2,rfl⟩
    · rename_i s d
      exact ⟨.inr (.inl (s,d)),rfl⟩
    · rename_i s d
      exact ⟨.inr (.inr (.inl (s,d))),rfl⟩
    · rename_i s
      exact ⟨.inr (.inr (.inr s)),rfl⟩
    · exact ⟨.inl 3,rfl⟩)

open State

def mark (s : Bool) := if s then o else c
def label (s : Bool) (i : ℕ) := if s then opening i else closing i

theorem code_label (s : Bool) (i : ℕ) : code (label s i) = [mark s] ++ run i ++ [b] := by
  cases s <;> rfl

def padding (s d : Bool) : ℕ := if s = d then 2 else 0

def left (d : Bool) (k : ℕ) : Word := if d then run k else []
def right (d : Bool) (k : ℕ) : Word := if d then [] else run k

def center (s : Bool) : Word := [b, mark s]

def pairWord (s : Bool) (i j : ℕ) := run i ++ center s ++ run j

def edgeL (s : Bool) : Word := if s then [o] else [e,c]
def edgeR (s : Bool) : Word := if s then [b,e] else [b]

/-- A production emits a prefix and suffix around at most one new state. -/
structure Rule where
  src : State
  lhs : Word
  next : Option State
  rhs : Word
  deriving DecidableEq

def rules : List Rule :=
  [⟨root,[e],some root,[]⟩, ⟨root,[],some root,[e]⟩,
   ⟨root,[o],some pre,[]⟩, ⟨root,[c],some pre,[]⟩,
   ⟨pre,[a],some pre,[]⟩, ⟨pre,[b],some root,[]⟩,
   ⟨root,[],some post,[b]⟩, ⟨post,[],some post,[a]⟩,
   ⟨post,[],some root,[o]⟩, ⟨post,[],some root,[c]⟩] ++
   [true,false].flatMap (fun s =>
     [⟨root,edgeL s,some (single s),edgeR s⟩,
      ⟨single s,[],none,[]⟩, ⟨single s,run 2,some tail,[]⟩,
      ⟨tail,[],none,[]⟩, ⟨tail,[a],some tail,[]⟩] ++
     [true,false].flatMap (fun d =>
       [⟨root,[mark s],some (pair s d),[b]⟩,
        ⟨pair s d,[a],some (pair s d),[a]⟩,
        ⟨pair s d,left d (padding s d),some (extra s d),right d (padding s d)⟩,
        ⟨extra s d,left d 1,some (extra s d),right d 1⟩,
        ⟨extra s d,center s,none,[]⟩]))


inductive Builds : State → Word → Prop
  | stop (r : Rule) (hr : r ∈ rules) (h : r.next = none) : Builds r.src (r.lhs ++ r.rhs)
  | step (r : Rule) (hr : r ∈ rules) {t : State} {w : Word}
      (h : r.next = some t) : Builds t w → Builds r.src (r.lhs ++ w ++ r.rhs)

theorem emit {p q : State} {u v w : Word} (h : Rule.mk p u (some q) v ∈ rules)
    (hw : Builds q w) : Builds p (u ++ w ++ v) := .step _ h rfl hw

theorem done {p : State} {u v : Word} (h : Rule.mk p u none v ∈ rules) :
    Builds p (u ++ v) := .stop _ h rfl

theorem code_append_mem_errorLanguage (x : Block) {w : Word} (h : w ∈ errorLanguage) : code x ++ w ∈ errorLanguage := by
  obtain ⟨xs,hx,rfl⟩ := h
  exact ⟨x::xs, fun h' => hx (List.isChain_cons.mp h').2, rfl⟩

theorem append_code_mem_errorLanguage (x : Block) {w : Word} (h : w ∈ errorLanguage) : w ++ code x ∈ errorLanguage := by
  obtain ⟨xs,hx,rfl⟩ := h
  refine ⟨xs ++ [x],fun h' => hx (List.isChain_append.mp h').1, ?_⟩
  simp

theorem append_mem_errorLanguage_of_not_agree (x y : Block) (h : ¬ Agree x y) : code x ++ code y ∈ errorLanguage := by
  refine ⟨[x,y], ?_, by simp⟩
  simpa using h

theorem run_add (i j : ℕ) : run (i+j) = run i ++ run j := List.replicate_add i j a
theorem run_one : run 1 = [a] := rfl

def Spec : State → Word → Prop
  | root, w => w ∈ errorLanguage
  | pre, w => ∃ i v, v ∈ errorLanguage ∧ w = run i ++ [b] ++ v
  | post, w => ∃ i v, (v ∈ errorLanguage ∧ w = v ++ [mark true] ++ run i) ∨
      (v ∈ errorLanguage ∧ w = v ++ [mark false] ++ run i)
  | pair s d, w => ∃ i j, w = pairWord s i j ∧
      (if d then j + padding s d ≤ i else i + padding s d ≤ j)
  | extra s d, w => ∃ i, w = left d i ++ center s ++ right d i
  | single _, w => ∃ i, i ≠ 1 ∧ w = run i
  | tail, w => ∃ i, w = run i

theorem not_agree_label (s d : Bool) (i j : ℕ)
    (h : if d then j + padding s d ≤ i else i + padding s d ≤ j) :
    ¬ Agree (label s i) (label s j) := by
  cases s <;> cases d <;> simp [label, Agree, padding] at * <;> omega

theorem edge_mem_errorLanguage (s : Bool) (i : ℕ) (hi : i ≠ 1) :
    edgeL s ++ run i ++ edgeR s ∈ errorLanguage := by
  cases s
  · simpa [code, edgeL, edgeR] using append_mem_errorLanguage_of_not_agree leaf (closing i) hi
  · simpa [code, edgeL, edgeR] using append_mem_errorLanguage_of_not_agree (opening i) leaf hi

theorem spec_of_mem_rules (r : Rule) (hr : r ∈ rules) :
    (r.next = none → Spec r.src (r.lhs ++ r.rhs)) ∧
    ∀ t w, r.next = some t → Spec t w → Spec r.src (r.lhs ++ w ++ r.rhs) := by
  simp only [rules, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h|⟨s,_,h⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [Spec, Option.some.injEq, reduceCtorEq, false_implies, true_and,
      List.nil_append, List.append_nil]
    · rintro _ w rfl hw
      exact code_append_mem_errorLanguage leaf hw
    · rintro _ w rfl hw
      exact append_code_mem_errorLanguage leaf hw
    · rintro _ _ rfl ⟨i,v,hv,rfl⟩
      simpa [code] using code_append_mem_errorLanguage (opening i) hv
    · rintro _ _ rfl ⟨i,v,hv,rfl⟩
      simpa [code] using code_append_mem_errorLanguage (closing i) hv
    · rintro _ _ rfl ⟨i,v,hv,rfl⟩
      exact ⟨i+1,v,hv,by simp [run, List.replicate_succ]⟩
    · rintro _ w rfl hw
      exact ⟨0,w,hw,rfl⟩
    · rintro _ _ rfl ⟨i,v,hv|hv⟩
      · obtain ⟨hv,rfl⟩ := hv
        simpa [mark, code] using append_code_mem_errorLanguage (opening i) hv
      · obtain ⟨hv,rfl⟩ := hv
        simpa [mark, code] using append_code_mem_errorLanguage (closing i) hv
    · rintro _ _ rfl ⟨i,v,hv|hv⟩
      · obtain ⟨hv,rfl⟩ := hv
        exact ⟨i+1,v,.inl ⟨hv,by rw [run_add,run_one]; simp⟩⟩
      · obtain ⟨hv,rfl⟩ := hv
        exact ⟨i+1,v,.inr ⟨hv,by rw [run_add,run_one]; simp⟩⟩
    · rintro _ w rfl hw
      exact ⟨0,w,.inl ⟨hw,by simp [mark,run]⟩⟩
    · rintro _ w rfl hw
      exact ⟨0,w,.inr ⟨hw,by simp [mark,run]⟩⟩
  · rcases h with (rfl|rfl|rfl|rfl|rfl)|⟨d,_,rfl|rfl|rfl|rfl|rfl⟩
    all_goals simp only [Spec, Option.some.injEq, reduceCtorEq, false_implies, true_and,
      List.nil_append, List.append_nil]
    · rintro _ _ rfl ⟨i,hi,rfl⟩
      exact edge_mem_errorLanguage s i hi
    · exact ⟨fun _ => ⟨0,by decide,rfl⟩, by simp⟩
    · rintro _ _ rfl ⟨i,rfl⟩
      exact ⟨2+i,by omega,by rw [run_add]⟩
    · exact ⟨fun _ => ⟨0,rfl⟩,by simp⟩
    · rintro _ _ rfl ⟨i,rfl⟩
      exact ⟨i+1,by simp [run, List.replicate_succ]⟩
    · rintro _ _ rfl ⟨i,j,rfl,h⟩
      simpa [code_label, pairWord, center] using append_mem_errorLanguage_of_not_agree _ _ (not_agree_label s d i j h)
    · rintro _ _ rfl ⟨i,j,rfl,h⟩
      exact ⟨i+1,j+1,by simp only [pairWord, run, List.replicate_succ (n := i), List.replicate_succ' (n := j), List.cons_append, List.nil_append, List.append_assoc],
        by cases d <;> simp at * <;> omega⟩
    · rintro _ _ rfl ⟨i,rfl⟩
      cases d
      · exact ⟨0,i+padding s false,by simp [pairWord,left,right,run],by simp⟩
      · exact ⟨padding s true+i,0,by simp [pairWord,left,right,run]; rw [List.replicate_add, List.append_assoc],by simp⟩
    · rintro _ _ rfl ⟨i,rfl⟩
      exact ⟨i+1,by cases d <;> first | simp [left,right,run,List.replicate_succ'] <;> done | simp [left,right,run,List.replicate_succ]⟩
    · exact ⟨fun _ => ⟨0,by cases d <;> simp [left,right,run]⟩,by simp⟩

theorem spec_of_builds {p : State} {w : Word} (h : Builds p w) : Spec p w := by
  induction h with
  | stop r hr h => exact (spec_of_mem_rules r hr).1 h
  | step r hr h _ ih => exact (spec_of_mem_rules r hr).2 _ _ h ih

private theorem builds_extra (s d : Bool) (i : ℕ) :
    Builds (extra s d) (left d i ++ center s ++ right d i) := by
  induction i with
  | zero =>
    have h : Builds (extra s d) (center s ++ []) := done (by cases s <;> cases d <;> simp [rules])
    simpa [left,right,run] using h
  | succ i ih =>
    have h := emit (p := extra s d) (u := left d 1) (v := right d 1) (by cases s <;> cases d <;> simp [rules]) ih
    cases d
    · simpa [left,right,run,List.replicate_succ'] using h
    · simpa [left,right,run,List.replicate_succ] using h

private theorem builds_pair_base (s d : Bool) (k : ℕ) :
    Builds (pair s d) (left d (padding s d + k) ++ center s ++ right d (padding s d + k)) := by
  have h := emit (p := pair s d) (u := left d (padding s d)) (v := right d (padding s d))
    (by cases s <;> cases d <;> simp [rules]) (builds_extra s d k)
  cases d
  · simp [left,right,run_add] at h ⊢
    rw [← run_add, Nat.add_comm (padding s false), run_add]
    simpa using h
  · simp [left,right] at h ⊢
    rw [run_add]
    simpa using h

private theorem builds_pair (s d : Bool) (i j : ℕ)
    (h : if d then j + padding s d ≤ i else i + padding s d ≤ j) :
    Builds (pair s d) (pairWord s i j) := by
  induction i generalizing j with
  | zero =>
    cases d
    · simp at h
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      simpa [pairWord,left,right,run] using builds_pair_base s false k
    · simp at h
      obtain ⟨rfl,h'⟩ := h
      simpa [pairWord,left,right,run,h'] using builds_pair_base s true 0
  | succ i ih =>
    cases j with
    | zero =>
      cases d
      · simp at h
      · simp at h
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
        rw [hk]
        simpa [pairWord,left,right,run] using builds_pair_base s true k
    | succ j =>
      have h' : if d then j + padding s d ≤ i else i + padding s d ≤ j := by
        cases d <;> simp at * <;> omega
      have h₁ := emit (p := pair s d) (u := [a]) (v := [a]) (by cases s <;> cases d <;> simp [rules]) (ih j h')
      unfold pairWord
      rw [run, List.replicate_succ, run, List.replicate_succ']
      simpa [pairWord,run] using h₁

private theorem builds_of_not_agree_label (s : Bool) (i j : ℕ) (h : ¬ Agree (label s i) (label s j)) :
    Builds root (code (label s i) ++ code (label s j)) := by
  have hd : ∃ d : Bool, if d then j + padding s d ≤ i else i + padding s d ≤ j := by
    cases s
    · simp [Agree,label] at h
      by_cases h' : j ≤ i
      · exact ⟨true,by simpa [padding]⟩
      · exact ⟨false,by simp [padding]; omega⟩
    · simp [Agree,label] at h
      by_cases h' : i ≤ j
      · exact ⟨false,by simpa [padding]⟩
      · exact ⟨true,by simp [padding]; omega⟩
  obtain ⟨d,hd⟩ := hd
  have h₁ := emit (p := root) (u := [mark s]) (v := [b]) (by cases s <;> cases d <;> simp [rules]) (builds_pair s d i j hd)
  simpa [code_label, pairWord, center] using h₁

private theorem builds_single (s : Bool) (i : ℕ) (h : i ≠ 1) : Builds (single s) (run i) := by
  by_cases he : i = 0
  · subst i
    exact done (u := []) (v := []) (by cases s <;> simp [rules])
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
  have ht (j : ℕ) : Builds tail (run j) := by
    induction j with
    | zero => exact done (u := []) (v := []) (by simp [rules])
    | succ j ih =>
      simpa [run,List.replicate_succ] using emit (p := tail) (u := [a]) (v := []) (by simp [rules]) ih
  rw [run_add]
  simpa using emit (p := single s) (u := run 2) (v := []) (by cases s <;> simp [rules]) (ht k)

private theorem builds_of_not_agree (x y : Block) (h : ¬ Agree x y) : Builds root (code x ++ code y) := by
  cases x <;> cases y <;> simp [Agree] at h
  · exact builds_of_not_agree_label true _ _ h
  · simpa [code,edgeL,edgeR] using emit (p := root) (u := edgeL true) (v := edgeR true)
      (by simp [rules]) (builds_single true _ h)
  · exact builds_of_not_agree_label false _ _ h
  · simpa [code,edgeL,edgeR] using emit (p := root) (u := edgeL false) (v := edgeR false)
      (by simp [rules]) (builds_single false _ h)

private theorem builds_code_append (x : Block) {w : Word} (hw : Builds root w) : Builds root (code x ++ w) := by
  have h (i : ℕ) : Builds pre (run i ++ [b] ++ w) := by
    induction i with
    | zero => simpa [run] using emit (p := pre) (u := [b]) (v := []) (by simp [rules]) hw
    | succ i ih =>
      simpa [run,List.replicate_succ] using emit (p := pre) (u := [a]) (v := []) (by simp [rules]) ih
  cases x with
  | leaf => simpa [code] using emit (p := root) (u := [e]) (v := []) (by simp [rules]) hw
  | opening i =>
    simpa [code] using emit (p := root) (u := [o]) (v := []) (by simp [rules]) (h i)
  | closing i =>
    simpa [code] using emit (p := root) (u := [c]) (v := []) (by simp [rules]) (h i)

private theorem builds_append_code (x : Block) {w : Word} (hw : Builds root w) :
    Builds root (w ++ code x) := by
  have h (s : Bool) (i : ℕ) : Builds post (w ++ [mark s] ++ run i) := by
    induction i with
    | zero => simpa [run] using emit (p := post) (u := []) (v := [mark s]) (by cases s <;> simp [rules,mark]) hw
    | succ i ih =>
      simpa [run,List.replicate_succ'] using emit (p := post) (u := []) (v := [a]) (by simp [rules]) ih
  cases x with
  | leaf => simpa [code] using emit (p := root) (u := []) (v := [e]) (by simp [rules]) hw
  | opening i =>
    simpa [mark,code] using emit (p := root) (u := []) (v := [b]) (by simp [rules]) (h true i)
  | closing i =>
    simpa [mark,code] using emit (p := root) (u := []) (v := [b]) (by simp [rules]) (h false i)

theorem builds_of_mem_errorLanguage {w : Word} (hw : w ∈ errorLanguage) : Builds root w := by
  obtain ⟨xs,h,rfl⟩ := hw
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.isChain_cons] at h
    by_cases hc : xs.IsChain Agree
    · cases xs with
      | nil => simp at h
      | cons y ys =>
        have hb : ¬ Agree x y := by simpa [hc] using h
        have h₁ := builds_of_not_agree x y hb
        have h₂ (zs : List Block) : Builds root (code x ++ code y ++ encode zs) := by
          induction zs using List.reverseRecOn with
          | nil => simpa using h₁
          | append_singleton zs z ih =>
            simpa [List.append_assoc] using builds_append_code z ih
        simpa [List.append_assoc] using h₂ ys
    · exact builds_code_append x (ih hc)

theorem builds_root_iff (w : Word) : Builds root w ↔ w ∈ errorLanguage := ⟨spec_of_builds, builds_of_mem_errorLanguage⟩

end Mcflwn.Linear
