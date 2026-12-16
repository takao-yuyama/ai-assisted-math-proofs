import WNPowerRays
import WNPlaneCommensurator

/-! Direction comparisons for adjacent active children survive replacing
the initial values at active positions by arbitrary elements of their
commensurators. Inactive positions retain their original values. -/
namespace WNPlane.ActiveDirections
open MullerSchupp.ParentCosets (conj Related E)
open WellNestedWordProblem.PowerRays (separated)
attribute [local instance] WNPlane.projectInstance
variable {I G : Type} [Group G]

def transported (step : I→G) (label : I→Option G) (start : G) : List I→List G
  | [] => []
  | i::l => ((label i).map (conj start)).toList ++ transported step label (start*step i) l

def full (step label : I→G) := transported step (fun i => some (label i))

theorem translate (step : I→G) (label : I→Option G) (g x : G) (w : List I) :
    transported step label (g*x) w=(transported step label x w).map (conj g) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    cases e : label i with
    | none => simp [transported,e,mul_assoc,ih]
    | some a =>
      simp only [transported,e,Option.map_some,Option.toList_some,List.cons_append,List.nil_append,List.map_cons]
      exact congrArg₂ List.cons (MullerSchupp.ParentCosets.conj_comp g x a) (by rw [mul_assoc,ih])

theorem from_one (step : I→G) (label : I→Option G) (g : G) (w : List I) :
    transported step label g w=(transported step label 1 w).map (conj g) := by
  simpa using translate step label g 1 w

private theorem unconj (g : G) {x y : G} (h : Related (conj g x) (conj g y)) : Related x y := by
  have e := MullerSchupp.ParentCosets.related_conj g⁻¹ h
  simpa only [←MullerSchupp.ParentCosets.conj_comp,show MullerSchupp.GroupComparisons.GroupLaw.mul g⁻¹ g=1 from inv_mul_cancel g,
    show ∀x:G,conj 1 x=x from MullerSchupp.ParentCosets.one_conj] using e

/-- The first active direction agrees with one of the original directions,
since all preceding inactive values are fixed. -/
theorem head_agrees (base cur lab : I→G) (inc : I→Option G) (x : G) (w : List I)
    (fixed : ∀i∈w, inc i=none → cur i=base i)
    (agrees : ∀i∈w,∀s,inc i=some s→Related s (lab i))
    {a : G} {tail : List G} (eq : transported cur inc x w=a::tail) :
    ∃z∈full base lab x w,Related a z := by
  induction w generalizing x a tail with
  | nil => contradiction
  | cons i w ih =>
    cases e : inc i with
    | none =>
      have f := fixed i (by simp) e
      simp [transported,e,f] at eq
      obtain ⟨z,hz,rel⟩ := ih _ (fun i hi => fixed i (by simp [hi])) (fun i hi => agrees i (by simp [hi])) eq
      exact ⟨z,List.mem_cons_of_mem _ hz,rel⟩
    | some s =>
      have aeq : conj x s=a := (List.cons.inj (by simpa only [transported,e,Option.map_some,Option.toList_some,
        List.cons_append,List.nil_append] using eq)).1
      exact ⟨conj x (lab i),List.mem_cons_self,aeq ▸ MullerSchupp.ParentCosets.related_conj x (agrees i (by simp) _ e)⟩

/-- Membership in a direction stabilizer preserves both sides of the test
for equality with that direction. -/
theorem stabilizes {a g b : G} (hg : E a g) : Related a (conj g b) ↔ Related a b := by
  constructor
  · intro e; exact unconj g (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm hg) e)
  · intro e; exact MullerSchupp.ParentCosets.related_trans hg (MullerSchupp.ParentCosets.related_conj g e)

theorem active_separated (base cur lab : I→G) (inc : I→Option G) (w : List I)
    (fixed : ∀i∈w,inc i=none → cur i=base i)
    (agrees : ∀i∈w,∀s,inc i=some s→Related s (lab i))
    (pres : ∀i∈w,E (lab i) (cur i) ∧ E (lab i) (base i))
    (distinct : (full base lab 1 w).Pairwise (fun a b => ¬Related a b)) (x : G) :
    separated (transported cur inc x w) := by
  induction w generalizing x with
  | nil => trivial
  | cons i w ih =>
    change (conj 1 (lab i) :: full base lab (1*base i) w).Pairwise _ at distinct
    rw [one_mul,show conj 1 (lab i)=lab i from MullerSchupp.ParentCosets.one_conj _,List.pairwise_cons] at distinct
    have trans : full base lab (base i) w=(full base lab 1 w).map (conj (base i)) := from_one _ _ _ _
    rw [trans,List.pairwise_map] at distinct
    have rest := ih (fun j h => fixed j (by simp [h])) (fun j h => agrees j (by simp [h]))
      (fun j h => pres j (by simp [h])) (distinct.2.imp (by intro a b no rel; exact no (MullerSchupp.ParentCosets.related_conj _ rel)))
      (x*cur i)
    cases e : inc i with
    | none => simpa [transported,e] using rest
    | some c =>
      simp only [transported,e,Option.map_some,Option.toList_some,List.cons_append,List.nil_append]
      cases eq : transported cur inc (x*cur i) w with
      | nil => trivial
      | cons a tail =>
        refine ⟨?_,by simpa only [←eq] using rest⟩
        intro rel
        obtain ⟨v,hv,av⟩ := head_agrees base cur lab inc _ w (fun j h => fixed j (by simp [h]))
          (fun j h => agrees j (by simp [h])) eq
        rw [show full base lab (x*cur i) w=(full base lab 1 w).map (conj (x*cur i)) from from_one _ _ _ _] at hv
        obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hv
        rw [show conj (x*cur i) b=conj x (conj (cur i) b) from MullerSchupp.ParentCosets.conj_comp _ _ _] at av
        have same := unconj x (MullerSchupp.ParentCosets.related_trans rel av)
        have eb := (stabilizes (pres i (by simp)).1).mp
          (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (agrees i (by simp) _ e)) same)
        exact distinct.1 _ (List.mem_map.mpr ⟨b,mem,rfl⟩) ((stabilizes (pres i (by simp)).2).mpr eb)

theorem first_apart (base cur lab : I→G) (inc : I→Option G) (w : List I) (x a : G)
    (fixed : ∀i∈w,inc i=none → cur i=base i) (agrees : ∀i∈w,∀s,inc i=some s→Related s (lab i))
    (hx : E a x) (d : ∀b∈full base lab 1 w,¬Related a b)
    {s : G} {ss : List G} (first : transported cur inc x w=s::ss) : ¬Related a s := by
  obtain ⟨z,hz,sz⟩ := head_agrees base cur lab inc x w fixed agrees first
  rw [show full base lab x w=(full base lab 1 w).map (conj x) from from_one _ _ _ _] at hz
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
  exact fun rel => d b hb ((stabilizes hx).mp (MullerSchupp.ParentCosets.related_trans rel sz))

theorem length_transported (step : I→G) (inc : I→Option G) (x : G) (w : List I) :
    (transported step inc x w).length=(w.filter fun i => (inc i).isSome).length := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => cases e : inc i <;> simp [transported,e,ih]

theorem infinite_transported (step : I→G) (inc : I→Option G) (x : G) (w : List I)
    (live : ∀i∈w,∀c,inc i=some c→MullerSchupp.ParentCosets.InfiniteOrder c) :
    ∀g∈transported step inc x w,MullerSchupp.ParentCosets.InfiniteOrder g := by
  induction w generalizing x with
  | nil => simp [transported]
  | cons i w ih =>
    intro g hm
    have tail := ih (x*step i) (fun j hj => live j (by simp [hj]))
    cases e : inc i with
    | none => exact tail g (by simpa only [transported,e,Option.map_none,Option.toList_none,List.nil_append] using hm)
    | some c =>
      change g∈((inc i).map (conj x)).toList++transported step inc (x*step i) w at hm
      simp only [e,Option.map_some,Option.toList_some,List.cons_append,List.nil_append,List.mem_cons] at hm
      rcases hm with rfl|rest
      · exact MullerSchupp.ParentCosets.infinite_conj x (live i (by simp) c e)
      · exact tail g rest

def advance (step : I→G) (inc : I→Option G) (n : ℕ) (i : I) : G :=
  (inc i).elim 1 (fun c => c^n)*step i

theorem expanded_product (step : I→G) (inc : I→Option G) (n : ℕ) (x : G) (w : List I) :
    ((transported step inc x w).map (fun g => g^n)).prod * (x*(w.map step).prod) =
      x*(w.map (advance step inc n)).prod := by
  induction w generalizing x with
  | nil => simp [transported]
  | cons i w ih =>
    have h := ih (x*step i)
    cases e : inc i with
    | none =>
      simp only [transported,e,Option.map_none,Option.toList_none,List.nil_append,List.map_cons,List.prod_cons,advance,
        Option.elim_none,one_mul]
      simpa only [mul_assoc] using h
    | some c =>
      have conjp : (conj x c)^n=x*c^n*x⁻¹ := (map_pow (MulAut.conj x) c n).symm
      simp only [transported,e,Option.map_some,Option.toList_some,List.cons_append,List.nil_append,
        List.map_cons,List.prod_cons,advance,Option.elim_some,conjp]
      have mult := congrArg (fun y => (x*c^n*x⁻¹)*y) h
      simpa only [mul_assoc,inv_mul_cancel_left] using mult

#print axioms active_separated
end WNPlane.ActiveDirections
