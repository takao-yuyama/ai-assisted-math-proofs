import WNPlaneObstruction
import VirtuallyFreeWords
import Mathlib.GroupTheory.Coset.Card

/-! A finite right-coset cover by an embedded infinite cyclic subgroup gives
a free basis in the project's reduced-word definition. Includes the finite
case and passage to finite-index supergroups. -/
namespace WNPlane
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.FreeWordProblem (Signed Reduced letter flip FreeOn)
open MullerSchupp.VirtuallyFreeWords (IsVirtuallyFree)

variable {G : Type} [GroupLaw G]

private theorem reduced_tail (a : Signed Unit) (w : List (Signed Unit)) (h : Reduced (a::w)) : Reduced w := by
  rintro ⟨u,x,v,rfl⟩
  exact h ⟨a::u,x,v,rfl⟩

private theorem one_sign (a : Signed Unit) (w : List (Signed Unit)) (h : Reduced (a::w)) :
    w=List.replicate w.length a := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    have same : b=a := by
      by_contra diff
      have opposite : b=flip a := by
        obtain ⟨⟨⟩,i⟩ := a
        obtain ⟨⟨⟩,j⟩ := b
        cases i <;> cases j <;> simp_all [MullerSchupp.FreeWordProblem.flip]
      exact h ⟨[],a,w,by simp [opposite]⟩
    subst b
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons a) (ih a (reduced_tail a _ h))

private theorem rep_int (f : ℤ→G) (zero : f 0=GroupLaw.one)
    (add : ∀a b,f (a+b)=GroupLaw.mul (f a) (f b)) (sgn : Bool) (n : ℕ) :
    read (letter (fun _ : Unit => f 1)) (List.replicate n ((),sgn)) =
      f (if sgn then -(n : ℤ) else n) := by
  have neg : f (-1) = GroupLaw.inv (f 1) := by
    apply MullerSchupp.PathGrowth.inv_unique
    rw [←add,show (1 : ℤ)+(-1)=0 from rfl,zero]
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [List.replicate_succ]
    change GroupLaw.mul (letter (fun _ : Unit => f 1) ((),sgn)) (read _ _) = _
    rw [ih]
    cases sgn with
    | false =>
      change GroupLaw.mul (f 1) (f n)=f (n+1)
      rw [←add,add_comm]
    | true =>
      change GroupLaw.mul (GroupLaw.inv (f 1)) (f (-n))=f (-(n+1))
      rw [←neg,←add]; congr 1; omega

theorem cyclic_free_on (f : ℤ→G) (inj : Function.Injective f) (zero : f 0=GroupLaw.one)
    (add : ∀a b,f (a+b)=GroupLaw.mul (f a) (f b)) :
    FreeOn (fun _ : Unit => f 1) := by
  intro w red id
  cases w with
  | nil => rfl
  | cons a w =>
    have same : a::w=List.replicate (w.length+1) a := by
      rw [List.replicate_succ]; exact congrArg (List.cons a) (one_sign _ _ red)
    obtain ⟨⟨⟩,sgn⟩ := a
    rw [same,rep_int f zero add,←zero] at id
    have e := inj id
    cases sgn <;> simp at e <;> omega

theorem cyclic_cover_free (f : ℤ→G) (inj : Function.Injective f) (zero : f 0=GroupLaw.one)
    (add : ∀a b,f (a+b)=GroupLaw.mul (f a) (f b)) (rs : List G)
    (cover : ∀g, ∃ r∈rs, ∃z, g=GroupLaw.mul (f z) r) : IsVirtuallyFree G := by
  refine ⟨Unit,fun _ => f 1,cyclic_free_on f inj zero add,rs,?_⟩
  intro g
  obtain ⟨r,hr,z,eq⟩ := cover g
  refine ⟨r,hr,?_⟩
  cases z with
  | ofNat n => exact ⟨List.replicate n ((),false),by simpa [rep_int f zero add] using eq⟩
  | negSucc n =>
    refine ⟨List.replicate (n+1) ((),true),?_⟩
    rw [rep_int f zero add]
    exact eq

theorem finite_free [Finite G] : IsVirtuallyFree G := by
  classical
  let _ : Fintype G := Fintype.ofFinite _
  refine ⟨Empty,Empty.elim,?_,(Finset.univ : Finset G).toList,?_⟩
  · intro w _ _; cases w with | nil => rfl | cons x _ => exact x.1.elim
  · intro g; exact ⟨g,by simp,[],(GroupLaw.one_mul g).symm⟩

/-- Mathlib's multiplication and the concrete project word evaluation. -/
@[instance_reducible] def mathGroup (G : Type) [g : GroupLaw G] : Group G where
  mul := g.mul
  mul_assoc := g.assoc
  one := g.one
  one_mul := g.one_mul
  mul_one := g.mul_one
  inv := g.inv
  inv_mul_cancel := g.inv_mul

@[instance_reducible] def projectLaw (G : Type) [Group G] : GroupLaw G where
  one := 1
  mul := (· * ·)
  inv := (·⁻¹)
  assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul_cancel
  mul_inv := mul_inv_cancel

section Mathlib
variable {X : Type} [Group X]
local instance projectInstance {Y : Type} [Group Y] : GroupLaw Y := projectLaw Y

theorem right_reps (H : Subgroup X) [H.FiniteIndex] :
    ∃ rs : List X, ∀ x : X, ∃ r∈rs, x*r⁻¹ ∈ H := by
  classical
  let _ : Fintype (X ⧸ H) := Fintype.ofFinite _
  let qs := (Finset.univ : Finset (X ⧸ H)).toList
  let rep (q : X ⧸ H) := q.out⁻¹
  refine ⟨qs.map rep,?_⟩
  intro x
  let q : X ⧸ H := ↑(x⁻¹)
  have lift : (↑(x⁻¹) : X ⧸ H)=↑q.out := (QuotientGroup.out_eq' q).symm
  have coset := QuotientGroup.eq.mp lift
  exact ⟨rep q,List.mem_map.mpr ⟨q,by simp [qs],rfl⟩,by simpa [rep] using coset⟩

theorem finite_index_extension (H : Subgroup X) [H.FiniteIndex] (vf : IsVirtuallyFree H) :
    IsVirtuallyFree X := by
  classical
  obtain ⟨I,base,fr,ts,cover⟩ := vf
  let gen : I→X := fun i => (base i : X)
  have word (w : List (Signed I)) : read (letter gen) w = ((read (letter base) w : H) : X) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      obtain ⟨i,s⟩ := a
      cases s <;> change _ * read (letter gen) w = _ <;> rw [ih] <;> rfl
  obtain ⟨rs,rr⟩ := right_reps H
  refine ⟨I,gen,?_,ts.flatMap (fun t : H => rs.map (fun r => (t:X)*r)),?_⟩
  · intro w red e; exact fr w red (Subtype.ext ((word w).symm.trans e))
  · intro x
    obtain ⟨r,hr,mem⟩ := rr x
    let g : H := ⟨x*r⁻¹,mem⟩
    obtain ⟨t,ht,w,eq⟩ := cover g
    refine ⟨(t:X)*r,(List.mem_flatMap (f := fun a : H => rs.map (fun b => (a:X)*b))).mpr ⟨t,ht,List.mem_map.mpr ⟨r,hr,rfl⟩⟩,w,?_⟩
    have e := congrArg (fun s : H => (s:X)) eq
    change x*r⁻¹ = ((read (letter base) w : H) : X) * (t:X) at e
    change x = read (letter gen) w * ((t:X)*r)
    rw [word,←mul_assoc,←e,inv_mul_cancel_right]

end Mathlib
end WNPlane
