import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.GroupTheory.Perm.Basic

/-! Canonical completion of one label in a finite immersed graph.
Each maximal directed chain is closed from its last vertex to its
first. Directed cycles and original edges are preserved. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open Relation Function
variable {V:Type} {R:V→V→Prop}

structure PartialBijection (R:V→V→Prop) : Prop where
  next : ∀{x y z},R x y→R x z→y=z
  prev : ∀{x y z},R y x→R z x→y=z

def Source (R:V→V→Prop) (x:V) := ∀y,¬R y x
def Sink (R:V→V→Prop) (x:V) := ∀y,¬R x y

def Completed (R:V→V→Prop) (x y:V) : Prop :=
  R x y ∨ Sink R x ∧ Source R y ∧ ReflTransGen R y x

theorem PartialBijection.reverse (h:PartialBijection R) : PartialBijection (swap R) :=
  ⟨h.prev,h.next⟩

private theorem source_unique (h:PartialBijection R) {a b v:V} (sa:Source R a)
    (p:ReflTransGen R a v) (sb:Source R b) (q:ReflTransGen R b v) : a=b := by
  induction p with
  | refl =>
    rcases q.cases_tail with eq|⟨u,_,e⟩
    · exact eq
    · exact (sa u e).elim
  | @tail u v p e ih =>
    rcases q.cases_tail with eq|⟨w,p',e'⟩
    · exact (sb u (eq ▸ e)).elim
    · obtain rfl:=h.prev e e'
      exact ih p'

theorem completed_unique (h:PartialBijection R) {x y z:V}
    (hy:Completed R x y) (hz:Completed R x z) : y=z := by
  rcases hy with e|⟨sink,sa,p⟩ <;> rcases hz with e'|⟨sink',sb,q⟩
  · exact h.next e e'
  · exact (sink' _ e).elim
  · exact (sink _ e').elim
  · exact source_unique h sa p sb q

theorem completed_reverse {x y:V} (e:Completed R x y) : Completed (swap R) y x := by
  rcases e with h|⟨sink,source,path⟩
  · exact Or.inl h
  · exact Or.inr ⟨source,sink,reflTransGen_swap.mpr path⟩

private theorem source_of_sink [Finite V] (h:PartialBijection R) (x:V) (stop:Sink R x) :
    ∃y,Source R y ∧ ReflTransGen R y x := by
  classical
  by_contra! none
  let A:Type:={v:V // ReflTransGen R v x}
  let _ : Finite A:=Finite.of_injective (fun v:A=>v.val) Subtype.val_injective
  have extends_ (a:A) : ∃b:A,R b.val a.val := by
    by_contra! no
    have source:Source R a.val := fun z p=>no ⟨z,a.property.head p⟩ p
    exact none a.val source a.property
  choose predecessor edge using extends_
  have inj:Injective predecessor := by
    intro a b eq
    apply Subtype.ext
    exact h.next (edge a) (eq ▸ edge b)
  obtain ⟨a,eq⟩:=Finite.surjective_of_injective inj (⟨x,.refl⟩:A)
  have e:=edge a
  rw [eq] at e
  exact stop a.val e

theorem completed_exists [Finite V] (h:PartialBijection R) (x:V) : ∃y,Completed R x y := by
  classical
  by_cases has:∃y,R x y
  · obtain ⟨y,e⟩:=has; exact ⟨y,Or.inl e⟩
  · have sink:Sink R x:=fun y e=>has ⟨y,e⟩
    obtain ⟨y,source,path⟩:=source_of_sink h x sink
    exact ⟨y,Or.inr ⟨sink,source,path⟩⟩

noncomputable def rotation [Finite V] (h:PartialBijection R) : Equiv.Perm V := by
  let f (x:V):=(completed_exists h x).choose
  have edge (x:V):Completed R x (f x):=(completed_exists h x).choose_spec
  have inj:Injective f:=by
    intro x y eq
    exact completed_unique h.reverse (completed_reverse (edge x)) (eq ▸ completed_reverse (edge y))
  exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

theorem rotated [Finite V] (h:PartialBijection R) (x:V) : Completed R x (rotation h x) :=
  (completed_exists h x).choose_spec

theorem rotation_eq [Finite V] (h:PartialBijection R) {x y:V} (e:Completed R x y) : rotation h x=y :=
  completed_unique h (rotated h x) e

#print axioms rotation_eq
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

