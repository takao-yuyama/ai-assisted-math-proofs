import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalSquares
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Index

/-! The canonical completed permutations give a finite action of the
right-angled Artin group. Open and closed labelled paths from the
same base vertex are separated by its finite-index stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type}

def relators (E:L→L→Prop) : Set (FreeGroup L) := {w | ∃a b,E a b ∧
  w=(FreeGroup.of a*FreeGroup.of b)*(FreeGroup.of b*FreeGroup.of a)⁻¹}

abbrev Artin (E:L→L→Prop) := PresentedGroup (relators E)
abbrev gen (E:L→L→Prop) (a:L) : Artin E := PresentedGroup.of a

theorem gen_commute {E:L→L→Prop} {a b:L} (edge:E a b) : Commute (gen E a) (gen E b) := by
  have eq:=PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels:=relators E) ⟨a,b,edge,rfl⟩
  change gen E a * gen E b = gen E b * gen E a
  simpa only [gen,PresentedGroup.of,map_mul] using eq

def artinLift {A:Type} [Group A] {E:L→L→Prop} (f:L→A) (comm:∀a b,E a b→Commute (f a) (f b)) : Artin E→*A :=
  PresentedGroup.toGroup (f:=f) (by
    rintro _ ⟨a,b,e,rfl⟩
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of,(comm a b e).eq,mul_inv_cancel])

theorem artinLift_gen {A:Type} [Group A] {E:L→L→Prop} (f:L→A) (comm:∀a b,E a b→Commute (f a) (f b)) (a:L) :
    artinLift f comm (gen E a)=f a := PresentedGroup.toGroup.of _

structure Local (E:L→L→Prop) (V:Type) where
  edge : L→V→V→Prop
  injective_edges : ∀a,PartialBijection (edge a)
  corners : ∀a b,E a b→Independent (edge a) (edge b)

variable {E:L→L→Prop} (X:Local E V)

inductive Path : V→Artin E→V→Prop
  | nil (x:V) : Path x 1 x
  | plus {o x y:V} {g:Artin E} (a:L) : Path o g x→X.edge a x y→Path o (g*gen E a) y
  | minus {o x y:V} {g:Artin E} (a:L) : Path o g x→X.edge a y x→Path o (g*(gen E a)⁻¹) y

noncomputable def actionHom [Finite V] : Artin E→*Equiv.Perm V :=
  artinLift (fun a=>(rotation (X.injective_edges a))⁻¹) (fun a b e=>(rotations_commute (X.injective_edges a) (X.injective_edges b) (X.corners a b e)).inv_inv)

theorem action_gen [Finite V] (a:L) : actionHom X (gen E a)=(rotation (X.injective_edges a))⁻¹ := artinLift_gen ..

theorem path_action [Finite V] {o x:V} {g:Artin E} (path:Path X o g x) : actionHom X g x=o := by
  induction path with
  | nil => simp
  | plus a _ edge ih =>
    have step:=rotation_eq (X.injective_edges a) (Or.inl edge)
    rw [map_mul,Equiv.Perm.mul_apply,action_gen,←step]
    simpa using ih
  | minus a _ edge ih =>
    have step:=rotation_eq (X.injective_edges a) (Or.inl edge)
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,action_gen,inv_inv,step,ih]

noncomputable def pulledStabilizer [Finite V] (o:V) : Subgroup (Artin E) :=
  (MulAction.stabilizer (Equiv.Perm V) o).comap (actionHom X)

theorem separates [Finite V] (o:V) : ∃K:Subgroup (Artin E),K.FiniteIndex ∧
    (∀g,Path X o g o→g∈K) ∧ ∀g y,Path X o g y→y≠o→g∉K := by
  let K:=pulledStabilizer X o
  have _ : Finite (Equiv.Perm V):=inferInstance
  refine ⟨K,inferInstanceAs ((MulAction.stabilizer (Equiv.Perm V) o).comap (actionHom X)).FiniteIndex,
    fun g p=>path_action X p,?_⟩
  intro g y path ne mem
  have fix:actionHom X g o=o:=mem
  exact ne ((actionHom X g).injective ((path_action X path).trans fix.symm))

#print axioms separates
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

