import WellNestedWordProblem.CubicalGeometry.DescendingColors
import Mathlib.GroupTheory.GroupAction.Defs

/-! A germ carries its descending wall type. Using a quotient of
coloured germs keeps the group action independent of transports
between dependent wall-type indices. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

variable {E Z : Type} (label : E→Z) (N : Z→Finset Z) (k n : ℕ)

def germPaintSetoid : Setoid (E×(Z→Fin n)) where
  r p q := p.1=q.1 ∧ Same N k p.2 q.2 (label p.1)
  iseqv := {
    refl := fun p=>⟨rfl,(same_equivalence N k (label p.1)).refl p.2⟩
    symm := by
      rintro ⟨p,c⟩ ⟨q,d⟩ ⟨(rfl : p=q),same⟩
      exact ⟨rfl,(same_equivalence N k (label p)).symm same⟩
    trans := by
      rintro ⟨p,c⟩ ⟨q,d⟩ ⟨r,e⟩ ⟨(rfl : p=q),cd⟩ ⟨(rfl : p=r),de⟩
      exact ⟨rfl,(same_equivalence N k (label p)).trans cd de⟩ }

abbrev ColoredGerm := Quotient (germPaintSetoid label N k n)

def coloredGerm (e : E) (c : Z→Fin n) : ColoredGerm label N k n :=
  Quotient.mk _ (e,c)

theorem colored_germ_eq {e f : E} {c d : Z→Fin n} :
    coloredGerm label N k n e c=coloredGerm label N k n f d ↔
      e=f ∧ Same N k c d (label e) :=
  ⟨Quotient.exact,fun h=>Quotient.sound (s:=germPaintSetoid label N k n) h⟩

variable {Q : Type} [Group Q] [MulAction Q E] [MulAction Q Z]

@[instance_reducible] def coloredGermAction
    (labels : ∀ (g : Q) e,label (g • e)=g • label e)
    (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a)) :
    MulAction Q (ColoredGerm label N k n) where
  smul g := Quotient.map (fun p=>(g • p.1,fun z=>p.2 (g⁻¹ • z))) (by
    rintro ⟨e,c⟩ ⟨f,d⟩ ⟨(rfl : e=f),same⟩
    refine ⟨rfl,?_⟩
    change Same N k (c ∘ MulAction.toPerm g⁻¹) (d ∘ MulAction.toPerm g⁻¹) (label (g • e))
    apply (same_natural N (MulAction.toPerm g⁻¹) (moves g⁻¹) k _ c d).mpr
    change Same N k c d (g⁻¹ • label (g • e))
    rw [labels,inv_smul_smul]
    exact same)
  one_smul p := by
    obtain ⟨⟨e,c⟩,rfl⟩ := Quotient.mk_surjective p
    apply congrArg (Quotient.mk _)
    exact Prod.ext (one_smul Q e) (funext (by simp))
  mul_smul g h p := by
    obtain ⟨⟨e,c⟩,rfl⟩ := Quotient.mk_surjective p
    apply congrArg (Quotient.mk _)
    refine Prod.ext (mul_smul g h e) (funext (fun x=>?_))
    change c ((g*h)⁻¹ • x)=c (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev,mul_smul]

theorem colored_germ_moves
    (labels : ∀ (g : Q) e,label (g • e)=g • label e)
    (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
    (g : Q) (e : E) (c : Z→Fin n) :
    letI := coloredGermAction label N k n labels moves
    g • coloredGerm label N k n e c=coloredGerm label N k n (g • e) (fun z=>c (g⁻¹ • z)) := rfl

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.colored_germ_eq
#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.colored_germ_moves
