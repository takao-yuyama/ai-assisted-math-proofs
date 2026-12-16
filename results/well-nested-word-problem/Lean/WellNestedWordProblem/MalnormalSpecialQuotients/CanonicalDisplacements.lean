import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalSquares
import Mathlib.Order.Lattice.Nat

/-! The displacement assigned to a completed edge is one on
original edges and minus the length of the return chain on newly
added edges. Independent rotations preserve this signed length. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open Relation Function
variable {V:Type} {R S:V→V→Prop}

inductive Steps (R:V→V→Prop) (x:V) : Nat→V→Prop
  | nil : Steps R x 0 x
  | snoc {n y z} : Steps R x n y → R y z → Steps R x (n+1) z

theorem path_steps {x y:V} (p:ReflTransGen R x y) : ∃n,Steps R x n y := by
  induction p with
  | refl => exact ⟨0,.nil⟩
  | tail _ e ih =>
    obtain ⟨n,p⟩:=ih
    exact ⟨_,p.snoc e⟩

noncomputable def length (R:V→V→Prop) (x y:V) := sInf {n|Steps R x n y}

theorem attained {x y:V} (p:ReflTransGen R x y) : Steps R x (length R x y) y :=
  Nat.sInf_mem (path_steps p)

theorem steps_map (f:V→V) (edge:∀{a b},R a b→R (f a) (f b)) {x y n} (p:Steps R x n y) :
    Steps R (f x) n (f y) := by
  induction p with
  | nil => exact .nil
  | snoc _ e ih => exact ih.snoc (edge e)

noncomputable def displacement [Finite V] (h:PartialBijection R) (x:V) : Int := by
  classical
  exact if ∃y,R x y then 1 else -(length R (rotation h x) x: Int)

theorem displacement_map [Finite V] (h:PartialBijection R) (f:Equiv.Perm V)
    (forward:∀{a b},R a b→R (f a) (f b)) (back:∀{a b},R a b→R (f.symm a) (f.symm b)) (x:V) :
    displacement h (f x)=displacement h x := by
  classical
  have rot:=rotation_eq h (completed_map (S:=R) f (fun p=>forward p) (fun p=>back p) (rotated h x))
  have ex : (∃y,R (f x) y) ↔ ∃y,R x y := by
    constructor
    · rintro ⟨y,e⟩; exact ⟨f.symm y,by simpa using back e⟩
    · rintro ⟨y,e⟩; exact ⟨f y,forward e⟩
  have len: length R (f (rotation h x)) (f x)=length R (rotation h x) x := by
    apply congrArg sInf
    ext n
    constructor
    · intro p
      simpa using steps_map (R:=R) f.symm (fun p=>back p) p
    · exact fun p=>steps_map (R:=R) f (fun p=>forward p) p
  simp only [displacement,ex,rot,len]

theorem displacement_independent [Finite V] (h:PartialBijection R) (hs:PartialBijection S)
    (ind:Independent S R) (x:V) : displacement h (rotation hs x)=displacement h x := by
  apply displacement_map h (rotation hs) (fun e=>rotated_preserves hs ind e)
  intro a b e
  have rev : Independent (swap S) R:=⟨ind.np,ind.pp,ind.nn,ind.pn⟩
  have eq (u:V) : (rotation hs).symm u=rotation hs.reverse u := by
    have p:=completed_reverse (rotated hs ((rotation hs).symm u))
    rw [Equiv.apply_symm_apply] at p
    exact (rotation_eq hs.reverse p).symm
  rw [eq,eq]
  exact rotated_preserves hs.reverse rev e

theorem Independent.symm (h:Independent R S) : Independent S R :=
  ⟨fun a b=>let ⟨t,p,q⟩:=h.pp b a; ⟨t,q,p⟩,fun a b=>let ⟨t,p,q⟩:=h.pn b a; ⟨t,q,p⟩,
    fun a b=>let ⟨t,p,q⟩:=h.np b a; ⟨t,q,p⟩,fun a b=>let ⟨t,p,q⟩:=h.nn b a; ⟨t,q,p⟩⟩

#print axioms displacement_independent
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

