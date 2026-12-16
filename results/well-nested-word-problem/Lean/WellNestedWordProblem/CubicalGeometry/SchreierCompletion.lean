import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! Extend a finite labelled subgraph of any Schreier graph of a free
group to a finite covering graph. The extension preserves every path
in the prescribed finite family, including inverse traversals. -/
namespace WellNestedWordProblem.CubicalGeometry.Schreier
variable {A X:Type}

/-- Complete the edges of a single generator between the chosen vertices
to a permutation of those same vertices. -/
theorem complete_edges (B:Finset X) (e:Equiv.Perm X) :
    ∃p:Equiv.Perm B,∀x:B,∀h:e x.val∈B,(p x).val=e x.val := by
  classical
  let D := {x:B // e x.val∈B}
  let left (x:D) : B := x.val
  let right (x:D) : B := ⟨e x.val.val,x.property⟩
  have r : Function.Injective right := fun u v eq=>Subtype.ext (Subtype.ext (e.injective (congrArg Subtype.val eq)))
  obtain ⟨σ,acts⟩ := Equiv.Perm.exists_extending_pair left right Subtype.val_injective r
  exact ⟨σ,fun x h=>congrArg Subtype.val (acts ⟨x,h⟩)⟩

def signed (e:A→Equiv.Perm X) (t:A×Bool) : Equiv.Perm X := if t.2 then e t.1 else (e t.1)⁻¹

def walk (e:A→Equiv.Perm X) (x:X) : List (A×Bool)→X
  | [] => x
  | t::w => signed e t (walk e x w)

def visited (e:A→Equiv.Perm X) (x:X) : List (A×Bool)→List X
  | [] => [x]
  | t::w => walk e x (t::w)::visited e x w

theorem here (e:A→Equiv.Perm X) (x:X) (w:List (A×Bool)) : walk e x w∈visited e x w := by
  cases w <;> simp [walk,visited]

theorem multiply (e:A→Equiv.Perm X) (x:X) (w:List (A×Bool)) :
    (FreeGroup.lift e (FreeGroup.mk w)) x=walk e x w := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih]
    cases t with | mk a b => cases b <;> rfl

theorem follow (B:Finset X) (e:A→Equiv.Perm X) (p:A→Equiv.Perm B)
    (pos:∀a,∀x:B,e a x.val∈B→(p a x).val=e a x.val)
    (x:B) (w:List (A×Bool)) (inside:∀y∈visited e x.val w,y∈B) :
    (walk p x w).val=walk e x.val w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨a,b⟩ := t
    have tail := ih (fun y hy=>inside y (List.mem_cons_of_mem _ hy))
    have last := inside _ (here e x.val ((a,b)::w))
    cases b with
    | true =>
      change (p a (walk p x w)).val=e a (walk e x.val w)
      exact (pos a _ (tail ▸ last)).trans (congrArg (e a) tail)
    | false =>
      let v:B := ⟨(e a).symm (walk e x.val w),last⟩
      have edge : e a v.val=(walk p x w).val := (e a).apply_symm_apply _ |>.trans tail.symm
      have h : p a v=walk p x w := Subtype.ext ((pos a v (edge ▸ (walk p x w).property)).trans edge)
      exact congrArg Subtype.val ((p a).symm_apply_eq.mpr h.symm)

theorem finite_cover (ρ:FreeGroup A→*Equiv.Perm X) (x:X) (tests:Finset (FreeGroup A)) :
    ∃(B:Finset X) (at_:B) (ψ:FreeGroup A→*Equiv.Perm B),at_.val=x ∧ ∀g∈tests,(ψ g at_).val=ρ g x := by
  classical
  let e (a:A) := ρ (FreeGroup.of a)
  have eq : FreeGroup.lift e=ρ := FreeGroup.lift.apply_symm_apply ρ
  let B := insert x ((tests.toList.flatMap (fun g=>visited e x g.toWord)).toFinset)
  let at_:B := ⟨x,Finset.mem_insert_self ..⟩
  choose p extend_ using fun a=>complete_edges B (e a)
  refine ⟨B,at_,FreeGroup.lift p,rfl,?_⟩
  intro g hg
  have visit (y:X) (hy:y∈visited e x g.toWord) : y∈B :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨g,Finset.mem_toList.mpr hg,hy⟩))
  have h := follow B e p extend_ at_ g.toWord visit
  rw [←multiply,←multiply,FreeGroup.mk_toWord,eq] at h
  exact h

#print axioms finite_cover
end WellNestedWordProblem.CubicalGeometry.Schreier
