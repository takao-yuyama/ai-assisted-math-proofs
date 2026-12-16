import HeadOrderedFibers
import CenterGeodesic

/-! The two-color finite-fiber estimate applied to a genuine group word
problem. The inverse of the marked cyclic generator is a source terminal. -/
namespace TreeAdjoiningLanguages.HeadDistortion

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets (pow InfiniteOrder)
open MullerSchupp.CyclicWeightCoordinates (zpow zpow_add zpow_infinite_kernel)
open MullerSchupp.CenterGeometry MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.HeadOrderedFibers
variable {G N T : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

theorem power_unique {z : G} (inf : InfiniteOrder z) {n k : Nat} (same : pow z n=pow z k) : n=k := by
  have eq : zpow z ((n : Int) + -(k : Int))=𝟙 := by
    rw [zpow_add,← zpow_inv]
    change pow z n ⋆ ι (pow z k)=𝟙
    rw [same,GroupLaw.mul_inv]
  have zero := zpow_infinite_kernel inf _ eq; omega

theorem mem_sum {xs : List Nat} {n : Nat} (mem : n ∈ xs) : n≤xs.sum := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · have small := ih tail; simp only [List.sum_cons]; omega

theorem finite_power_fiber {ev : T → G} (m : Marking ev) {z : G} (inf : InfiniteOrder z)
    (l : Nat) : ∃ M, ∀ w : List T, w.length=l → ∀ n, read ev w=pow z n → n≤M := by
  classical
  let condition (w : List T) := ∃ n, read ev w=pow z n
  let exponent (w : List T) := if e : condition w then Classical.choose e else 0
  refine ⟨((ballWords m.letters l).map exponent).sum,?_⟩
  intro w len n eq
  have good : condition w := ⟨n,eq⟩
  have rep : read ev w=pow z (exponent w) := by
    simpa [exponent,good] using Classical.choose_spec good
  have one := power_unique inf (eq.symm.trans rep)
  rw [one]; exact mem_sum (List.mem_map.mpr ⟨w,ball_contains _ m.all l (by omega),rfl⟩)

theorem repeat_read (ev : T → G) (a : T) (n : Nat) : read ev (List.replicate n a)=pow (ev a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,MullerSchupp.GrammarDifferences.read,ih,pow,MullerSchupp.ParentCosets.pow_commutes]

def normal (u : List T) (n : Nat) := u.map some ++ List.replicate n none

theorem normal_project (copy : T) (u : List T) (n : Nat) :
    (normal u n).map (untag copy)=u++List.replicate n copy := by
  simp [normal,List.map_map,Function.comp_def,untag]

theorem counts (u : List T) (n : Nat) :
    (normal u n).countP Option.isSome=u.length ∧ (normal u n).countP Option.isNone=n := by
  have ls : (u.map some).countP Option.isSome=u.length ∧ (u.map some).countP Option.isNone=0 := by
    induction u with
    | nil => exact ⟨rfl,rfl⟩
    | cons a xs ih => simp [ih.1,ih.2]
  have bs : (List.replicate n (none : Option T)).countP Option.isSome=0 ∧
      (List.replicate n (none : Option T)).countP Option.isNone=n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [List.replicate_succ,ih.1,ih.2]
  simp [normal,List.countP_append,ls.1,ls.2,bs.1,bs.2]

theorem projects_power {ev : T → G} {copy : T} {z : G} (inverse : ev copy=ι z) (u : List T) (n : Nat) :
    read ev ((normal u n).map (untag copy))=𝟙 ↔ read ev u=pow z n := by
  rw [normal_project,read_append,repeat_read,inverse,MullerSchupp.ParentCosets.pow_inv]
  constructor
  · intro e; have right := congrArg (fun a => a ⋆ pow z n) e; simpa [GroupLaw.assoc] using right
  · intro e; rw [e,GroupLaw.mul_inv]

/-- Explicit cyclic undistortion on a finite symmetric marking whose alphabet
includes a letter representing the inverse of the chosen generator. -/
theorem marked_linear {ev : T → G} (m : Marking ev) {h : HeadRules N T} {start : N}
    (correct : WordProblem ev h start) (ns : List N) (covers : ∀ x, x ∈ ns)
    {z : G} (inf : InfiniteOrder z) (copy : T) (inverse : ev copy=ι z) :
    ∃ C I : Nat, ∀ n, n ≤ I+C*m.norm.len (pow z n) := by
  let C := 2^((labels ns).length+1)
  refine ⟨C,C,?_⟩
  have finite (k : Nat) : ∃ M, ∀ {A x y}, accepts start A → Head (decorated h copy) A x y →
      (x++y).countP Option.isSome=k → (x++y).countP Option.isNone≤M := by
    obtain ⟨M,limit⟩ := finite_power_fiber m inf k
    refine ⟨M,?_⟩; intro A x y root d hk
    obtain ⟨gen,⟨u,n,eq⟩⟩ := (decorated_exact h start copy (x++y)).mp ⟨A,x,y,root,d,rfl⟩
    change x++y=normal u n at eq
    rw [eq] at gen hk ⊢
    rw [(counts u n).1] at hk
    rw [(counts u n).2]
    exact limit u hk n ((projects_power inverse _ _).mp ((correct _).mp gen))
  intro n
  obtain ⟨u,rep,len⟩ := m.shortest (pow z n)
  have generated : Generates h start ((normal u n).map (untag copy)) :=
    (correct _).mpr ((projects_power inverse u n).mpr rep)
  obtain ⟨A,x,y,root,d,full⟩ := (decorated_exact h start copy (normal u n)).mpr ⟨generated,⟨u,n,rfl⟩⟩
  have linear := TreeAdjoiningLanguages.HeadFiniteFibers.head_linear _ _ _ (all_labels ns covers) _ _ finite root d
  rw [full,(counts u n).1,(counts u n).2,len,Nat.mul_add,Nat.mul_one] at linear
  exact (Nat.add_comm C (C*m.norm.len (pow z n))) ▸ linear

end TreeAdjoiningLanguages.HeadDistortion
