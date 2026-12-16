import WNGeometryFiniteRelativePresentation
import WNPlaneCyclic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group

/-! Lift each peripheral coset to ordinary free words by its cyclic
coordinate. For a fixed peripheral label the freely reduced increments
range over a finite set independently of the coset and its basepoint. -/
namespace WellNestedWordProblem.Geometry.Electric.Combing
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.Relative
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
local instance (priority:=low) toGroup (H : Type) [GroupLaw H] : Group H := WNPlane.mathGroup H

theorem natPower (a : G) (n : Nat) : MullerSchupp.ParentCosets.pow a n=a^n := by
  induction n with
  | zero => exact (pow_zero a).symm
  | succ n ih => change MullerSchupp.ParentCosets.pow a n*a=a^(n+1); rw [ih,pow_succ]

theorem integerPower (a : G) (n : Int) : MullerSchupp.CyclicWeightCoordinates.zpow a n=a^n := by
  cases n with
  | ofNat n => exact (natPower a n).trans (zpow_natCast _ _).symm
  | negSucc n => change MullerSchupp.ParentCosets.pow a⁻¹ (n+1)=_; simp [natPower,zpow_negSucc,inv_pow]

/-- Big powers already forces every selected cyclic coordinate to have
infinite order; injectivity is derived instead of assumed. -/
theorem infinite_axis (big : Powers.BigPowers A.gen) (i : I) : Function.Injective (fun n : Int => A.gen i ^ n) := by
  classical
  intro p q eq
  have trivial : A.gen i ^ (p-q)=1 := by simp [zpow_sub,eq]
  have vanishes (n : Nat) : Powers.eval A.gen n [(i,p-q)]=1 := by
    simp [Powers.eval,integerPower,zpow_mul,trivial]
  have h := Powers.projection_zero big i [(i,p-q)] vanishes
  simpa [Powers.projection,sub_eq_zero] using h

noncomputable def spelling (m : Marking ev) (g : G) : FreeGroup T :=
  (((m.generates g).choose).map FreeGroup.of).prod

theorem spelling_value (m : Marking ev) (g : G) : FreeGroup.lift ev (spelling m g)=g := by
  have val (w : List T) : FreeGroup.lift ev (w.map FreeGroup.of).prod=read ev w := by
    induction w with
    | nil => simp; rfl
    | cons t w ih => simp [MullerSchupp.GrammarDifferences.read,ih]; rfl
  exact (val _).trans (m.generates g).choose_spec

private def cosets (P : Presentation A) (j : J) : Setoid G where
  r x y := Peripheral A j (x⁻¹*y)
  iseqv := by
    refine ⟨fun x => by rw [inv_mul_cancel]; exact (P.subgroup j).unit,?_,?_⟩
    · intro x y xy
      have h := (P.subgroup j).inverse xy
      change Peripheral A j ((x⁻¹*y)⁻¹) at h
      simpa using h
    · intro x y z xy yz
      have h := (P.subgroup j).mult xy yz
      change Peripheral A j ((x⁻¹*y)*(y⁻¹*z)) at h
      simpa [mul_assoc] using h

private noncomputable def origin (P : Presentation A) (j : J) (x : G) :=
  Quotient.out (Quotient.mk (cosets P j) x)

private theorem at_origin (P : Presentation A) (j : J) (x : G) : Peripheral A j ((origin P j x)⁻¹*x) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (cosets P j) x))

private theorem same_origin (P : Presentation A) (j : J) (x h : G) (hh : Peripheral A j h) :
    origin P j (x*h)=origin P j x := by
  apply congrArg Quotient.out
  apply Eq.symm
  exact Quotient.sound (show Peripheral A j (x⁻¹*(x*h)) by simpa using hh)

private theorem coordinates_exist (P : Presentation A) (j : J) (x : G) :
    ∃ z : Int, ∃ r ∈ P.reps j, x=origin P j x * (A.gen (A.base j)^z*r) := by
  obtain ⟨f,r,hr,n,sp⟩ := P.spell j _ (at_origin P j x)
  change (origin P j x)⁻¹*x = MullerSchupp.CyclicWeightCoordinates.zpow _ (sign f n) * r at sp
  rw [integerPower] at sp
  exact ⟨sign f n,r,hr,by simpa using congrArg (fun y => origin P j x*y) sp⟩

private noncomputable def exponent (P : Presentation A) (j : J) (x : G) := (coordinates_exist P j x).choose
private noncomputable def residue (P : Presentation A) (j : J) (x : G) := (coordinates_exist P j x).choose_spec.choose

private theorem coordinate (P : Presentation A) (j : J) (x : G) :
    residue P j x∈P.reps j ∧ x=origin P j x * (A.gen (A.base j)^exponent P j x*residue P j x) :=
  (coordinates_exist P j x).choose_spec.choose_spec

noncomputable def vertexWord (m : Marking ev) (P : Presentation A) (j : J) (x : G) : FreeGroup T :=
  spelling m (A.gen (A.base j)) ^ exponent P j x * spelling m (residue P j x)

noncomputable def increment (m : Marking ev) (P : Presentation A) (j : J) (x h : G) : FreeGroup T :=
  (vertexWord m P j x)⁻¹ * vertexWord m P j (x*h)

@[simp] theorem increment_value (m : Marking ev) (P : Presentation A) (j : J)
    (x h : G) (hh : Peripheral A j h) : FreeGroup.lift ev (increment m P j x h)=h := by
  have atX := (coordinate P j x).2
  have atY := (coordinate P j (x*h)).2
  rw [same_origin P j x h hh] at atY
  have atX' : (origin P j x)⁻¹*x=A.gen (A.base j)^exponent P j x*residue P j x :=
    (inv_mul_eq_iff_eq_mul).mpr atX
  have atY' : (origin P j x)⁻¹*(x*h)=A.gen (A.base j)^exponent P j (x*h)*residue P j (x*h) :=
    (inv_mul_eq_iff_eq_mul).mpr atY
  simp only [increment,vertexWord,map_mul,map_inv,map_zpow,spelling_value,←atX',←atY']
  group

/-- The contribution of a fixed peripheral label to an ordinary face has
only finitely many possibilities across *all* translates of that face. -/
theorem finite_increments (m : Marking ev) (P : Presentation A) (big : Powers.BigPowers A.gen)
    (j : J) (h : G) (hh : Peripheral A j h) :
    ∃ ls : List (FreeGroup T), ∀ x, increment m P j x h∈ls := by
  classical
  let a := A.gen (A.base j)
  let offset (r s : G) := if e : ∃ k : Int, a^k=r*h*s⁻¹ then e.choose else 0
  let candidate (r s : G) := (spelling m r)⁻¹ * spelling m a ^ offset r s * spelling m s
  refine ⟨(P.reps j).flatMap (fun r => (P.reps j).map (candidate r)),?_⟩
  intro x
  let r := residue P j x
  let s := residue P j (x*h)
  let i := exponent P j x
  let k := exponent P j (x*h)
  have same := (coordinate P j (x*h)).2
  rw [same_origin P j x h hh] at same
  have start := (coordinate P j x).2
  have join : (a^i*r)*h=a^k*s := by
    apply mul_left_cancel (a:=origin P j x)
    calc origin P j x*((a^i*r)*h) = (origin P j x*(a^i*r))*h := (mul_assoc ..).symm
         _ = x*h := by rw [←start]
         _ = origin P j x*(a^k*s) := same
  have ratio : a^(k-i)=r*h*s⁻¹ := by
    rw [show k-i=(-i)+k by omega,zpow_add,zpow_neg]
    have eq : a^k = (a^i*r)*h*s⁻¹ := by rw [join]; group
    rw [eq]; group
  have ex : ∃ v : Int, a^v=r*h*s⁻¹ := ⟨_,ratio⟩
  have unique : offset r s=k-i := by
    rw [show offset r s=ex.choose by simp [offset,ex]]
    exact infinite_axis big (A.base j) (ex.choose_spec.trans ratio.symm)
  have eq : candidate r s=increment m P j x h := by
    change (spelling m r)⁻¹ * spelling m a ^ offset r s * spelling m s =
      (spelling m a ^ i * spelling m r)⁻¹ * (spelling m a ^ k * spelling m s)
    rw [unique,show k-i=(-i)+k by omega,zpow_add,zpow_neg]
    group
  exact List.mem_flatMap.mpr ⟨r,(coordinate P j x).1,List.mem_map.mpr ⟨s,(coordinate P j (x*h)).1,eq⟩⟩

#print axioms finite_increments
end WellNestedWordProblem.Geometry.Electric.Combing
