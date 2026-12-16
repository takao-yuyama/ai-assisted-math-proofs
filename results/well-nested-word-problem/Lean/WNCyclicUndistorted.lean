import WNGroupExponents
import WNLinearFibers
import ParentCosets

/-! Positive powers of an infinite-order element have linear lower
word-length growth for every finite monoid marking with a well-nested word
problem. The argument counts an initial unary block and a signed spelling
independently; no symmetric or nonempty alphabet is assumed. -/
namespace WellNestedWordProblem.CyclicUndistorted
open WellNestedMCFG MullerSchupp.ParentCosets
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.GroupComparisons (GroupLaw)
local notation "𝟙" => GroupLaw.one
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv

theorem pow_injective {G : Type} [GroupLaw G] {a : G} (order : InfiniteOrder a) :
    Function.Injective (pow a) := by
  have le (i j : Nat) (ij : i ≤ j) (eq : pow a i = pow a j) : i=j := by
    by_contra ne
    have e : pow a i ⋆ pow a (j-i) = pow a i := by
      rw [← MullerSchupp.ParentCosets.pow_add,Nat.add_sub_of_le ij,eq]
    have done_ := congrArg (fun x => ι (pow a i) ⋆ x) e
    rw [MullerSchupp.PathGrowth.inv_left,GroupLaw.inv_mul] at done_
    exact order (j-i) (by omega) done_
  intro i j eq
  rcases Nat.le_total i j with h | h
  · exact le i j h eq
  · exact (le j i h eq.symm).symm

def encoding (n : Nat) (w : List T) : List (Option T) :=
  List.replicate n none ++ w.map some

private def colour : Option T → Fin 2
  | none => 0
  | some _ => 1

private theorem shape {w : List (Option T)} :
    (w.map colour).Pairwise (· ≤ ·) ↔ ∃ n v, w = encoding n v := by
  constructor
  · intro h
    induction w with
    | nil => exact ⟨0,[],rfl⟩
    | cons a w ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
      obtain ⟨n,v,rfl⟩ := ih tail
      cases a with
      | none => exact ⟨n+1,v,by simp [encoding,List.replicate_succ]⟩
      | some a =>
        cases n with
        | zero => exact ⟨0,a::v,by simp [encoding]⟩
        | succ n =>
          have present : (0 : Fin 2) ∈ (encoding (n+1) v).map colour :=
            List.mem_map.mpr ⟨none,by simp [encoding,List.replicate_succ],rfl⟩
          exact False.elim ((by decide : ¬ (1:Fin 2)≤0) (head _ present))
  · rintro ⟨n,v,rfl⟩
    have eq : (encoding n v).map colour =
        List.replicate n (0 : Fin 2) ++ List.replicate v.length 1 := by
      simp [encoding,colour,List.map_map,Function.comp_def,List.map_const']
    rw [eq,List.pairwise_append]
    refine ⟨List.pairwise_replicate_of_refl,List.pairwise_replicate_of_refl,?_⟩
    intro a ha b hb
    rw [(List.mem_replicate.mp ha).2,(List.mem_replicate.mp hb).2]
    decide

private def weight : Option T → Nat × Nat
  | none => (0,1)
  | some _ => (1,0)

private theorem counts (n : Nat) (w : List T) :
    MCFG.value weight (encoding n w) = (w.length,n) := by
  have term : ∀v : List T, MCFG.value weight (v.map some) = (v.length,0) := by
    intro v
    induction v with
    | nil => rfl
    | cons a v ih => rw [List.map_cons,MCFG.value_cons,ih]; ext <;> simp [weight,Nat.add_comm]
  induction n with
  | zero => simpa [encoding] using term w
  | succ n ih =>
    change MCFG.value weight (none :: encoding n w) = _
    rw [MCFG.value_cons,ih]
    ext <;> simp [weight,Nat.add_comm]

private def marked (ev : T → G) [GroupLaw G] (a : G) : Option T → G
  | none => ι a
  | some t => ev t

private theorem eval {G T : Type} [GroupLaw G] (ev : T → G) (a : G) (n : Nat) (w : List T) :
    read (marked ev a) (encoding n w) = ι (pow a n) ⋆ read ev w := by
  have term : ∀v : List T, read (marked ev a) (v.map some) = read ev v := by
    intro v; induction v with
    | nil => rfl
    | cons t v ih => exact congrArg ((ev t) ⋆ ·) ih
  induction n with
  | zero =>
    have invOne : ι (𝟙 : G) = 𝟙 := (MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul (𝟙 : G))).symm
    simpa [encoding,pow,invOne] using term w
  | succ n ih =>
    change ι a ⋆ read (marked ev a) (encoding n w) = _
    rw [ih,pow,MullerSchupp.PathGrowth.inv_product,GroupLaw.assoc]

/-- Exponent/length pairs for actual shortest or nonshortest spellings. -/
theorem pairs_semilinear {G T : Type} [GroupLaw G] {ev : T → G} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (orig : IsWellNestedMCFL {w | read ev w=𝟙}) (a : G) :
    IsSemilinearSet {p : Nat × Nat | ∃ w, w.length=p.1 ∧ read ev w=pow a p.2} := by
  let alph := none :: m.letters.map some
  have all (q : Option T) : q∈alph := by cases q <;> simp [alph,m.all]
  have ambient := WNPlane.word_problem_pull m alph all (marked ev a) orig
  let summary (w : List (Option T)) := WellNestedWordProblem.BoundedSlices.summary (w.map colour)
  have cat (u u' v v' : List (Option T)) (eu : summary u=summary u') (evv : summary v=summary v') :
      summary (u++v)=summary (u'++v') := by
    simpa [summary,List.map_append] using WellNestedWordProblem.BoundedSlices.summary_append _ _ _ _ eu evv
  have cut := WNPlane.regular_closed ambient summary cat (fun s => s.2=true)
  have sem := WellNestedWordProblem.ParikhGrammar.semilinear_of_wellNested cut weight
  convert sem using 1
  ext p
  constructor
  · rintro ⟨w,hw,eq⟩
    refine ⟨encoding p.2 w,⟨?_,?_⟩,?_⟩
    · change read (marked ev a) _=𝟙
      rw [eval,eq,GroupLaw.inv_mul]
    · simpa [summary,WellNestedWordProblem.BoundedSlices.summary] using shape.mpr ⟨p.2,w,rfl⟩
    · simpa [hw] using counts p.2 w
  · rintro ⟨v,⟨unit,sort⟩,rfl⟩
    have h : (v.map colour).Pairwise (· ≤ ·) := by simpa [summary,WellNestedWordProblem.BoundedSlices.summary] using sort
    obtain ⟨n,w,rfl⟩ := shape.mp h
    refine ⟨w,by rw [counts],?_⟩
    change read (marked ev a) (encoding n w)=𝟙 at unit
    rw [eval] at unit
    rw [counts]
    have e := congrArg (fun b => pow a n ⋆ b) unit
    simpa [MullerSchupp.PathGrowth.inv_left'] using e

/-- There is a uniform linear upper bound on the exponent in terms of the
length of each ambient spelling of its power. -/
theorem undistorted {G T : Type} [GroupLaw G] {ev : T → G} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (orig : IsWellNestedMCFL {w | read ev w=𝟙}) (a : G) (inf : InfiniteOrder a) :
    ∃ C, ∀ n w, read ev w = pow a n → n ≤ C*(w.length+1) := by
  classical
  let _ := WNPlane.finite_of_list m.letters m.all
  let _ := Fintype.ofFinite T
  let exp (v : List T) := if h : ∃ n,read ev v=pow a n then h.choose else 0
  have unique (v : List T) (n : Nat) (eq : read ev v=pow a n) : exp v=n := by
    have h : ∃ n,read ev v=pow a n := ⟨n,eq⟩
    simpa [exp,h] using (pow_injective inf (h.choose_spec.symm.trans eq))
  have finite : WellNestedWordProblem.LinearFibers.BoundedFibers {p : Nat × Nat | ∃ w,w.length=p.1 ∧ read ev w=pow a p.2} := by
    intro i
    refine ⟨Finset.univ.sup (fun v : Fin i → T => exp (List.ofFn v)),?_⟩
    rintro p ⟨w,hw,hr⟩ pi
    subst i
    rw [←hw]
    rw [← unique w p.2 hr]
    simpa only [List.ofFn_getElem] using Finset.le_sup (f := fun v : Fin w.length → T => exp (List.ofFn v))
      (Finset.mem_univ (fun i : Fin w.length => w[i.val]))
  obtain ⟨C,b⟩ := WellNestedWordProblem.LinearFibers.bound (pairs_semilinear m orig a) finite
  exact ⟨C,fun n w h => b (w.length,n) ⟨w,rfl,h⟩⟩

#print axioms undistorted
end WellNestedWordProblem.CyclicUndistorted
