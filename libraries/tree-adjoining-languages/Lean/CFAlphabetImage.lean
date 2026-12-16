import CheckedPathLanguages

namespace TreeAdjoiningLanguages.CFAlphabetImage
open MullerSchupp.FiniteCFGAssembly MullerSchupp.CheckedPathLanguages
variable {T U A : Type}

def relabel (r : Rules T A) (f : T → U) : Rules U A
  | a, .empty => r a .empty
  | a, .letter t => ∃ s, f s=t ∧ r a (.letter s)
  | a, .unit b => r a (.unit b)
  | a, .pair b c => r a (.pair b c)
  | a, .triple b c d => r a (.triple b c d)

theorem forward {r : Rules T A} (f : T → U) {a w} (t : Tree r a w) :
    Tree (relabel r f) a (w.map f) := by
  induction t with
  | empty r => exact .empty r
  | letter r => exact .letter ⟨_,rfl,r⟩
  | unit r _ ih => exact .unit r ih
  | pair r _ _ ih jh => simp only [List.map_append]; exact .pair r ih jh
  | triple r _ _ _ ih jh kh => simp only [List.map_append]; exact .triple r ih jh kh

theorem backward {r : Rules T A} {f : T → U} {a w} (t : Tree (relabel r f) a w) :
    ∃ v, Tree r a v ∧ v.map f=w := by
  induction t with
  | empty r => exact ⟨[],.empty r,rfl⟩
  | letter r => obtain ⟨v,rfl,rule⟩ := r; exact ⟨[v],.letter rule,rfl⟩
  | unit r _ ih => obtain ⟨v,t,eq⟩ := ih; exact ⟨v,.unit r t,eq⟩
  | pair r _ _ ih jh =>
    obtain ⟨u,tu,rfl⟩ := ih; obtain ⟨v,tv,rfl⟩ := jh
    exact ⟨u++v,.pair r tu tv,by simp⟩
  | triple r _ _ _ ih jh kh =>
    obtain ⟨u,tu,rfl⟩ := ih; obtain ⟨v,tv,rfl⟩ := jh; obtain ⟨w,tw,rfl⟩ := kh
    exact ⟨(u++v)++w,.triple r tu tv tw,by simp⟩

theorem image {L : List T → Prop} (cf : IsContextFree L) (f : T → U) :
    IsContextFree (fun w => ∃ v, L v ∧ v.map f=w) := by
  obtain ⟨n,r,s,lang⟩ := cf
  refine ⟨n,relabel r f,s,?_⟩
  intro w
  constructor
  · intro t; obtain ⟨v,t,eq⟩ := backward t; exact ⟨v,(lang v).mp t,eq⟩
  · rintro ⟨v,h,rfl⟩; exact forward _ ((lang _).mpr h)

def readThrough (r : Rules U A) (f : T → U) : Rules T A
  | a, .empty => r a .empty
  | a, .letter t => r a (.letter (f t))
  | a, .unit b => r a (.unit b)
  | a, .pair b c => r a (.pair b c)
  | a, .triple b c d => r a (.triple b c d)

private theorem map_tree {r : Rules U A} {f : T → U} {a w} (t : Tree (readThrough r f) a w) :
    Tree r a (w.map f) := by
  induction t with
  | empty h => exact .empty h
  | letter h => exact .letter h
  | unit h _ ih => exact .unit h ih
  | pair h _ _ ih jh => simpa only [List.map_append] using Tree.pair (rules := r) h ih jh
  | triple h _ _ _ ih jh kh => simpa only [List.map_append] using Tree.triple (rules := r) h ih jh kh

private theorem lift_tree {r : Rules U A} {f : T → U} {a v} (t : Tree r a v) :
    ∀ w, w.map f=v → Tree (readThrough r f) a w := by
  induction t with
  | empty h => intro w eq; obtain rfl := List.map_eq_nil_iff.mp eq; exact .empty h
  | letter h =>
    intro w eq
    obtain ⟨a,tail,rfl,one,last⟩ := List.map_eq_cons_iff.mp eq
    obtain rfl := List.map_eq_nil_iff.mp last
    apply Tree.letter
    change r _ (.letter (f a))
    rw [one]
    exact h
  | unit h _ ih => exact fun w eq => .unit h (ih w eq)
  | pair h _ _ ih jh =>
    intro w eq
    obtain ⟨p,q,rfl,ep,eq⟩ := List.map_eq_append_iff.mp eq
    exact .pair h (ih _ ep) (jh _ eq)
  | triple h _ _ _ ih jh kh =>
    intro w eq
    obtain ⟨u,z,rfl,eu,ez⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨x,y,rfl,ex,ey⟩ := List.map_eq_append_iff.mp eu
    exact .triple h (ih _ ex) (jh _ ey) (kh _ ez)

theorem preimage {L : List U → Prop} (cf : IsContextFree L) (f : T → U) :
    IsContextFree (fun w => L (w.map f)) := by
  obtain ⟨n,r,s,lang⟩ := cf
  exact ⟨n,readThrough r f,s,fun w => ⟨fun h => (lang _).mp (map_tree h),
    fun h => lift_tree ((lang _).mpr h) w rfl⟩⟩

end TreeAdjoiningLanguages.CFAlphabetImage
