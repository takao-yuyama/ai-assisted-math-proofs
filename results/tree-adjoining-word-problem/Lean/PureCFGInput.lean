import HeadFiniteFibers
import HeadLanguage

namespace TreeAdjoiningWordProblem.CFGrammarInput
open TreeAdjoiningLanguages.HeadFiniteFibers
open MullerSchupp.HeadLanguage (Symbol Terminal Binary embed)
open MullerSchupp.HeadSimulation (Head)

variable {T A B : Type}

private def atLetter (alpha : List T) (code : Nat) : Option T :=
  if code=0 then none else alpha[code-1]?

def «yield» (alpha : List T) : TreeAdjoiningLanguages.HeadFiniteFibers.Tree B → List T
  | .leaf _ code _ => if code=0 then [] else (alpha[code-1]?).toList
  | .fork _ l r => «yield» alpha l ++ «yield» alpha r

private theorem yield_leaf (alpha : List T) (m : B) (a b : Nat) :
    «yield» alpha (.leaf m a b) = (atLetter alpha a).toList := by
  unfold «yield» atLetter
  split <;> rfl

private def numRules (alpha : List T) (r : MullerSchupp.FiniteCFGAssembly.Rules T A)
    (decode : B → Symbol A) : Rules B where
  leaf m a b := b=0 ∧ a≤alpha.length ∧ Terminal r (decode m) (atLetter alpha a) none
  fork m i j := Binary r (decode m) (decode i) (decode j)
  small _ _ _ h := by omega

private theorem from_tree {alpha : List T} {r : MullerSchupp.FiniteCFGAssembly.Rules T A}
    {decode : B → Symbol A} (t : Tree B) (h : Valid (numRules alpha r decode) t) :
    Head (embed r) (decode (tag t)) («yield» alpha t) [] := by
  induction t with
  | leaf m a b =>
    rw [yield_leaf]
    exact Head.terminal (h := embed _) h.2.2
  | fork m l r ih jh =>
    simpa only [«yield»,List.append_nil,tag] using
      Head.left (h := embed _) h.1 (ih h.2.1) (jh h.2.2)

private theorem to_tree (alpha : List T) (all : ∀ t, t∈alpha)
    {r : MullerSchupp.FiniteCFGAssembly.Rules T A} (decode : B → Symbol A) (encode : Symbol A → B)
    (sectionEq : ∀ m, decode (encode m)=m) {m u v} (head : Head (embed r) m u v) :
    ∃ t : Tree B, tag t=encode m ∧ Valid (numRules alpha r decode) t ∧
      «yield» alpha t=u ∧ v=[] := by
  induction head with
  | @terminal m opt right rule =>
    have terminal : Terminal r m opt right := rule
    have empty : right=none := by cases terminal <;> rfl
    subst right
    obtain ⟨a,ha,ea⟩ : ∃ a, a≤alpha.length ∧ atLetter alpha a=opt := by
      cases opt with
      | none => exact ⟨0,Nat.zero_le _,rfl⟩
      | some x =>
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (all x)
        refine ⟨i.val+1,by have := i.isLt; omega,?_⟩
        simpa [atLetter,i.isLt] using hi
    refine ⟨.leaf (encode m) a 0,rfl,⟨rfl,ha,?_⟩,?_,rfl⟩
    · simpa only [sectionEq,ea] using terminal
    · rw [yield_leaf,ea]
  | @left m l r u v x y rule _ _ il ir =>
    obtain ⟨lt,le,lv,lu,rfl⟩ := il
    obtain ⟨rt,re,rv,ru,rfl⟩ := ir
    refine ⟨.fork (encode m) lt rt,rfl,⟨?_,lv,rv⟩,?_,rfl⟩
    · change Binary _ (decode (encode _)) (decode (tag lt)) (decode (tag rt))
      rw [le,re,sectionEq,sectionEq,sectionEq]
      exact rule
    · simp [«yield»,lu,ru]
  | right r => cases r
  | wrap r => cases r

theorem exists_binary {L : List T → Prop} (alpha : List T) (all : ∀ t, t∈alpha)
    (cf : MullerSchupp.CheckedPathLanguages.IsContextFree L) :
    ∃ n, ∃ h : TreeAdjoiningLanguages.HeadFiniteFibers.Rules (Fin n), ∃ start,
      (∀ m a b, h.leaf m a b → a≤alpha.length ∧ b=0) ∧
      ∀ w, L w ↔ ∃ t : TreeAdjoiningLanguages.HeadFiniteFibers.Tree (Fin n),
        TreeAdjoiningLanguages.HeadFiniteFibers.tag t=start ∧ TreeAdjoiningLanguages.HeadFiniteFibers.Valid h t ∧ «yield» alpha t=w := by
  classical
  obtain ⟨n,r,s,lang⟩ := cf
  let vs := List.finRange n
  let names : List (Symbol (Fin n)) := .empty :: vs.map Symbol.one ++
    vs.flatMap (fun a => vs.map (Symbol.pair a))
  have cover (a : Symbol (Fin n)) : a∈names := by
    cases a <;> simp [names,vs,List.mem_map,List.mem_flatMap]
  have named a : ∃ i, names.get i=a := List.mem_iff_get.mp (cover a)
  let enc a := Classical.choose (named a)
  have sec a : names.get (enc a)=a := Classical.choose_spec (named a)
  refine ⟨names.length,numRules alpha r names.get,enc (.one s),
    fun _ _ _ h => ⟨h.2.1,h.1⟩,?_⟩
  intro w
  constructor
  · intro d
    obtain ⟨t,te,tv,ty,_⟩ := to_tree alpha all names.get enc sec
      (MullerSchupp.HeadLanguage.embed_complete ((lang w).mpr d))
    exact ⟨t,te,tv,ty⟩
  · rintro ⟨t,te,tv,rfl⟩
    have d := from_tree t tv
    rw [te,sec] at d
    exact (lang _).mp (MullerSchupp.HeadLanguage.embed_sound d).1

end TreeAdjoiningWordProblem.CFGrammarInput

