import WellNestedWordProblem.CubicalGeometry.RegularChamberRefinement

/-! In a regular refinement the extra sheet value is constant
on each old component. Its stabilizer is exactly the chamber
stabilizer intersected with the chosen regular kernel. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation
open scoped Pointwise
noncomputable section

variable {Q X U : Type} [Group Q] [MulAction Q X]

def constantFactorEdges (r : X→X→Prop) (x y : X×U) : Prop :=
  r x.1 y.1 ∧ x.2=y.2

theorem constant_factor_reach_iff (r : X→X→Prop) (o t : X×U) :
    ReflTransGen (constantFactorEdges r) o t ↔ ReflTransGen r o.1 t.1 ∧ o.2=t.2 := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨.refl,rfl⟩
    | tail _ step ih => exact ⟨ih.1.tail step.1,ih.2.trans step.2⟩
  · rintro ⟨path,same⟩
    rcases o with ⟨x,u⟩
    rcases t with ⟨y,v⟩
    obtain rfl : u=v := same
    change ReflTransGen r x y at path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail ⟨step,rfl⟩

theorem stabilizer_constant_factor_component [MulAction Q (X×U)]
    (r : X→X→Prop) (ρ : Q→X→Equiv.Perm U)
    (moves : ∀ (g : Q) (x : X) (u : U),g • (x,u)=(g • x,ρ g x u))
    (constant : ∀ (g : Q) x y,r x y → ρ g x=ρ g y)
    (g : Q) (b : X×U) :
    (g • reachedSites (constantFactorEdges r) b=reachedSites (constantFactorEdges r) b) ↔
      (g • reachedSites r b.1=reachedSites r b.1) ∧ ρ g b.1 b.2=b.2 := by
  let C := reachedSites r b.1
  let A := reachedSites (constantFactorEdges r) b
  have blue (p : X×U) : p∈A ↔ p.1∈C ∧ b.2=p.2 := constant_factor_reach_iff r b p
  have ref (x : X) (atX : x∈C) : ρ g b.1=ρ g x := by
    change ReflTransGen r b.1 x at atX
    induction atX with
    | refl => rfl
    | tail _ h ih => exact ih.trans (constant g _ _ h)
  constructor
  · intro fixed
    have root : b∈A := ReflTransGen.refl
    have moved : g • b∈A := by
      have atMove : g • b∈g • A := Set.smul_mem_smul_set root
      rwa [show g • A=A from fixed] at atMove
    have bit : b.2=ρ g b.1 b.2 := by
      have m := ((blue (g • b)).mp moved).2
      rcases b with ⟨x,u⟩
      simpa only [moves] using m
    refine ⟨?_,bit.symm⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨x,atX,rfl⟩
      have lift : (x,b.2)∈A := (blue _).mpr ⟨atX,rfl⟩
      have lifted : g • (x,b.2)∈A := by
        have atMove : g • (x,b.2)∈g • A := Set.smul_mem_smul_set lift
        rwa [show g • A=A from fixed] at atMove
      have here := ((blue _).mp lifted).1
      rwa [moves] at here
    · intro y atY
      have lift : (y,b.2)∈A := (blue _).mpr ⟨atY,rfl⟩
      have present : (y,b.2)∈g • A := fixed.symm ▸ lift
      obtain ⟨⟨x,u⟩,atX,eq⟩ := present
      exact ⟨x,((blue _).mp atX).1,(congrArg Prod.fst ((moves g x u).symm.trans eq))⟩
  · rintro ⟨fixC,bit⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨x,u⟩,has,rfl⟩
      obtain ⟨atX,equal⟩ := (blue (x,u)).mp has
      have after : g • x∈C := by
        have atMove : g • x∈g • C := Set.smul_mem_smul_set atX
        rwa [show g • C=C from fixC] at atMove
      change g • (x,u)∈A
      rw [moves]
      apply (blue _).mpr
      refine ⟨after,?_⟩
      change b.2=u at equal
      change b.2=ρ g x u
      rw [←ref x atX,←equal,bit]
    · rintro ⟨y,u⟩ hy
      obtain ⟨atY,equal⟩ := (blue (y,u)).mp hy
      have exists_ : y∈g • C := fixC.symm ▸ atY
      obtain ⟨x,atX,turn⟩ := exists_
      refine ⟨(x,b.2),(blue _).mpr ⟨atX,rfl⟩,?_⟩
      change g • x=y at turn
      change g • (x,b.2)=(y,u)
      rw [moves,turn,←ref x atX,bit]
      exact Prod.ext rfl equal

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.stabilizer_constant_factor_component
