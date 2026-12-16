import CheckedPathLanguages

/-! The language presentation supplied by a finite head grammar in three-rule
normal form. Every ordinary finite context-free grammar embeds into it. -/
namespace MullerSchupp.HeadLanguage

open MullerSchupp.HeadSimulation MullerSchupp.CheckedPathLanguages MullerSchupp.FiniteCFGAssembly
variable {A B T : Type}

def Accepts (h : HeadRules A T) (s : A) (w : List T) : Prop :=
  ∃ u v, Head h s u v ∧ u ++ v = w

def IsHeadLanguage (L : List T → Prop) : Prop :=
  ∃ n, ∃ h : HeadRules (Fin n) T, ∃ s, ∀ w, Accepts h s w ↔ L w

def pullHead (h : HeadRules A T) (decode : B → A) : HeadRules B T where
  terminal a := h.terminal (decode a)
  left a b c := h.left (decode a) (decode b) (decode c)
  right a b c := h.right (decode a) (decode b) (decode c)
  wrap a b c := h.wrap (decode a) (decode b) (decode c)

theorem decode_tree {h : HeadRules A T} {decode : B → A} {b u v}
    (tree : Head (pullHead h decode) b u v) : Head h (decode b) u v := by
  induction tree with
  | terminal r => exact .terminal r
  | left r _ _ l t => exact .left r l t
  | right r _ _ l t => exact .right r l t
  | wrap r _ _ l t => exact .wrap r l t

theorem encode_tree {h : HeadRules A T} {decode : B → A} {encode : A → B}
    (sectionEq : ∀ a, decode (encode a) = a) {a u v}
    (tree : Head h a u v) : Head (pullHead h decode) (encode a) u v := by
  induction tree with
  | terminal r => exact .terminal (by simpa only [pullHead,sectionEq] using r)
  | left r _ _ l t => exact .left (by simpa only [pullHead,sectionEq] using r) l t
  | right r _ _ l t => exact .right (by simpa only [pullHead,sectionEq] using r) l t
  | wrap r _ _ l t => exact .wrap (by simpa only [pullHead,sectionEq] using r) l t

theorem of_named {L : List T → Prop} (h : HeadRules A T) (s : A) (names : List A)
    (allNames : ∀ a, a ∈ names) (exactLang : ∀ w, Accepts h s w ↔ L w) : IsHeadLanguage L := by
  classical
  have named a : ∃ i, names.get i=a := List.mem_iff_get.mp (allNames a)
  let encode a := Classical.choose (named a)
  have sec a : names.get (encode a)=a := Classical.choose_spec (named a)
  refine ⟨names.length,pullHead h names.get,encode s,?_⟩
  intro w
  constructor
  · rintro ⟨u,v,d,eq⟩
    exact (exactLang w).mp ⟨u,v,by simpa only [sec] using decode_tree d,eq⟩
  · intro hw
    obtain ⟨u,v,d,eq⟩ := (exactLang w).mpr hw
    exact ⟨u,v,encode_tree sec d,eq⟩

inductive Symbol (A : Type) where
  | one (a : A) | pair (a b : A) | empty

inductive Terminal (r : Rules T A) : Symbol A → Option T → Option T → Prop where
  | empty : Terminal r .empty none none
  | zero (rule : r a .empty) : Terminal r (.one a) none none
  | letter (rule : r a (.letter t)) : Terminal r (.one a) (some t) none

inductive Binary (r : Rules T A) : Symbol A → Symbol A → Symbol A → Prop where
  | unit (rule : r a (.unit b)) : Binary r (.one a) (.one b) .empty
  | pair (rule : r a (.pair b c)) : Binary r (.one a) (.one b) (.one c)
  | triple (rule : r a (.triple b c d)) : Binary r (.one a) (.one b) (.pair c d)
  | join : Binary r (.pair a b) (.one a) (.one b)

def embed (r : Rules T A) : HeadRules (Symbol A) T :=
  ⟨Terminal r,Binary r,fun _ _ _ => False,fun _ _ _ => False⟩

def meaning (r : Rules T A) : Symbol A → List T → Prop
  | .empty, w => w=[]
  | .one a, w => Tree r a w
  | .pair a b, w => ∃ u v, Tree r a u ∧ Tree r b v ∧ u++v=w

theorem embed_sound {r : Rules T A} {a u v} (d : Head (embed r) a u v) :
    meaning r a u ∧ v=[] := by
  induction d with
  | terminal rule =>
    cases rule with
    | empty => exact ⟨rfl,rfl⟩
    | zero r => exact ⟨.empty r,rfl⟩
    | letter r => exact ⟨.letter r,rfl⟩
  | left rule _ _ l t =>
    obtain ⟨lh,rfl⟩ := l
    obtain ⟨th,rfl⟩ := t
    simp only [List.append_nil]
    constructor
    · cases rule with
      | unit r => simpa only [meaning,show _ = [] from th,List.append_nil] using Tree.unit r lh
      | pair r => exact .pair r lh th
      | triple r =>
        obtain ⟨u,v,du,dv,rfl⟩ := th
        simpa only [meaning,List.append_assoc] using Tree.triple r lh du dv
      | join => exact ⟨_,_,lh,th,rfl⟩
    · trivial
  | right rule => cases rule
  | wrap rule => cases rule

theorem embed_complete {r : Rules T A} {a w} (d : Tree r a w) :
    Head (embed r) (.one a) w [] := by
  induction d with
  | empty rule => exact Head.terminal (h := embed _) (Terminal.zero rule)
  | letter rule => exact Head.terminal (h := embed _) (Terminal.letter rule)
  | unit rule _ ih =>
    simpa only [Option.toList_none,List.append_nil] using
      Head.left (h := embed r) (.unit rule) ih (Head.terminal Terminal.empty)
  | pair rule _ _ ih jh => simpa only [List.append_nil] using Head.left (h := embed r) (.pair rule) ih jh
  | triple rule _ _ _ ih jh kh =>
    simpa only [List.append_nil,List.append_assoc] using
      Head.left (h := embed r) (.triple rule) ih (Head.left Binary.join jh kh)

theorem of_isContextFree {L : List T → Prop} (cf : IsContextFree L) : IsHeadLanguage L := by
  obtain ⟨n,r,s,lang⟩ := cf
  let vs := List.finRange n
  let names : List (Symbol (Fin n)) := .empty :: vs.map Symbol.one ++
    vs.flatMap (fun a => vs.map (Symbol.pair a))
  have allNames (a : Symbol (Fin n)) : a ∈ names := by
    cases a <;> simp [names,vs,List.mem_map,List.mem_flatMap]
  apply of_named (embed r) (.one s) names allNames
  intro w
  constructor
  · rintro ⟨u,v,d,rfl⟩
    obtain ⟨du,rfl⟩ := embed_sound d
    exact (lang _).mp (by simpa only [meaning,List.append_nil] using du)
  · intro hw
    exact ⟨w,[],embed_complete ((lang w).mpr hw), List.append_nil w⟩

end MullerSchupp.HeadLanguage
