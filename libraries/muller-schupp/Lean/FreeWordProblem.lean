import HeadLanguage
import GrammarDifferences

/-! The word problem on a free basis. Freeness is stated by the ordinary
reduced-word criterion. The passage from cancellations to a finite grammar
is proved here, including insertion of a cancelling pair at any cut. -/
namespace MullerSchupp.FreeWordProblem
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.HeadLanguage MullerSchupp.HeadSimulation MullerSchupp.FiniteCFGAssembly MullerSchupp.CheckedPathLanguages MullerSchupp.GrammarDifferences
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one
local prefix:max "ι" => GroupLaw.inv

abbrev Signed (B : Type) := B × Bool

def flip {B : Type} (a : Signed B) : Signed B := (a.1,!a.2)

def letter {B G : Type} [GroupLaw G] (gen : B → G) (a : Signed B) :=
  if a.2 then ι (gen a.1) else gen a.1

@[simp] theorem letter_cancel {B G : Type} [GroupLaw G] (gen : B → G) (a : Signed B) :
    letter gen a ⋆ letter gen (flip a) = 𝟙 := by
  obtain ⟨b,s⟩ := a; cases s <;> simp [letter,flip]

variable {B G : Type} [GroupLaw G]

def Reduced (w : List (Signed B)) := ¬ ∃ u a v, w = u ++ a :: flip a :: v
def FreeOn (gen : B → G) : Prop :=
  ∀ w, Reduced w → read (letter gen) w = 𝟙 → w=[]

inductive Balanced : List (Signed B) → Prop where
  | empty : Balanced []
  | join : Balanced u → Balanced v → Balanced (u++v)
  | wrap (s : Signed B) : Balanced w → Balanced (s :: (w ++ [flip s]))

theorem balanced_pair (s : Signed B) : Balanced [s,flip s] := Balanced.wrap s .empty

theorem Balanced.insert {w : List (Signed B)} (d : Balanced w) (i : Nat) (s : Signed B) :
    Balanced (w.take i ++ s :: flip s :: w.drop i) := by
  induction d generalizing i with
  | empty => simpa using balanced_pair s
  | @join u v du dv first second =>
    by_cases early : i ≤ u.length
    · simpa only [List.take_append_of_le_length early,List.drop_append_of_le_length early,
        List.append_assoc,List.cons_append] using Balanced.join (first i) dv
    · have beyond : u.length ≤ i := by omega
      simpa only [List.take_append,List.take_of_length_le beyond,List.drop_append,
        List.drop_of_length_le beyond,List.nil_append,List.append_assoc] using
        Balanced.join du (second (i-u.length))
  | @wrap mid a dm ih =>
    cases i with
    | zero => simpa using Balanced.join (balanced_pair s) (.wrap a dm)
    | succ i =>
      by_cases early : i ≤ mid.length
      · simpa only [List.take_succ_cons,List.drop_succ_cons,List.take_append_of_le_length early,
          List.drop_append_of_le_length early,List.cons_append,List.append_assoc] using
          Balanced.wrap a (ih i)
      · have full : (a :: (mid++[flip a])).length ≤ i+1 := by simp; omega
        simpa only [List.take_of_length_le full,List.drop_of_length_le full] using
          Balanced.join (.wrap a dm) (balanced_pair s)

theorem balanced_unit (gen : B → G) {w} (d : Balanced w) : read (letter gen) w = 𝟙 := by
  induction d with
  | empty => rfl
  | join _ _ a b => simp [read_append,a,b]
  | wrap s _ ih => simp [MullerSchupp.GrammarDifferences.read,read_append,ih]

theorem balanced_of_unit (gen : B → G) (free : FreeOn gen) (w : List (Signed B))
    (unit : read (letter gen) w = 𝟙) : Balanced w := by
  classical
  by_cases reduced : Reduced w
  · rw [free w reduced unit]; exact .empty
  · obtain ⟨u,a,v,rfl⟩ : ∃ u a v, w=u++a::flip a::v := Classical.byContradiction reduced
    have same : read (letter gen) (u++v) = 𝟙 := by
      simpa only [read_append,MullerSchupp.GrammarDifferences.read,show ∀ v, letter gen a ⋆ (letter gen (flip a) ⋆ v) = v from fun v => by rw [← GroupLaw.assoc,letter_cancel,GroupLaw.one_mul]] using unit
    have shorter := balanced_of_unit gen free (u++v) same
    simpa only [List.take_left,List.drop_left] using shorter.insert u.length a
termination_by w.length
decreasing_by simp_all; omega

inductive Var (B : Type) where
  | start | sym (a : Signed B)
inductive Production : Rules (Signed B) (Var B) where
  | nil : Production .start .empty
  | cat : Production .start (.pair .start .start)
  | surround (a : Signed B) : Production .start (.triple (.sym a) .start (.sym (flip a)))
  | read (a : Signed B) : Production (.sym a) (.letter a)

private def means : Var B → List (Signed B) → Prop
  | .start, w => Balanced w
  | .sym a, w => w=[a]

private theorem tree_means {v w} (d : Tree (Production (B := B)) v w) : means v w := by
  induction d with
  | empty r => cases r; exact Balanced.empty
  | letter r => cases r; rfl
  | unit r => cases r
  | pair r _ _ x y => cases r; exact Balanced.join x y
  | triple r _ _ _ x y z =>
    cases r with
    | surround a =>
      change _ = [a] at x
      change _ = [flip a] at z
      rw [x,z]
      simpa only [means,List.singleton_append,List.cons_append,List.nil_append] using Balanced.wrap a y

private theorem tree_of_balanced {w : List (Signed B)} (d : Balanced w) : Tree Production .start w := by
  induction d with
  | empty => exact .empty .nil
  | join _ _ a b => exact .pair .cat a b
  | wrap a _ ih =>
    simpa using Tree.triple (.surround a) (Tree.letter (.read a)) ih (Tree.letter (.read (flip a)))

def signs (bs : List B) : List (Signed B) := bs.flatMap (fun b => [(b,false),(b,true)])
theorem all_signs {bs : List B} (all : ∀ b, b ∈ bs) (a : Signed B) : a ∈ signs bs := by
  obtain ⟨b,s⟩ := a; cases s <;> simp [signs,List.mem_flatMap,all]

theorem free_cfl (gen : B → G) (bs : List B) (all : ∀ b, b∈bs) (free : FreeOn gen) :
    IsContextFree (fun w => read (letter gen) w = 𝟙) := by
  classical
  let vs : List (Var B) := .start :: (signs bs).map Var.sym
  have covered (v : Var B) : v ∈ vs := by
    cases v with
    | start => simp [vs]
    | sym a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (all_signs all a))
  have named v : ∃ i, vs.get i=v := List.mem_iff_get.mp (covered v)
  let encode v := Classical.choose (named v)
  have sec v : vs.get (encode v)=v := Classical.choose_spec (named v)
  refine ⟨vs.length,pull Production vs.get,encode .start,?_⟩
  intro w
  constructor
  · intro d
    have o := tree_decode d
    rw [sec] at o
    exact balanced_unit gen (tree_means o)
  · intro unit
    exact tree_encode sec (tree_of_balanced (balanced_of_unit gen free w unit))

end MullerSchupp.FreeWordProblem
