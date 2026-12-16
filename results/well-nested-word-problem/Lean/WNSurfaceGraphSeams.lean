import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Card
/-! Pair the boundary components of the two copies of every orientable
surface in a graph of surfaces. At a cyclic vertex consecutive, distinct
incidences are paired, with opposite induced orientations. -/
namespace WellNestedWordProblem.SurfaceGraphSeams

variable {C:Type} (k:C→ℕ)
abbrev End := (c:C)×Fin (k c+2)
abbrev Sheet := End k × Bool

def sign (o:End k→Bool) (x:Sheet k) := x.2^^o x.1

def forward (x:End k) : End k := ⟨x.1,finRotate _ x.2⟩
def back (x:End k) : End k := ⟨x.1,(finRotate _).symm x.2⟩
theorem backward (x:End k) : back k (forward k x)=x := by
  rcases x with ⟨c,i⟩; exact congrArg (Sigma.mk c) ((finRotate _).symm_apply_apply i)
theorem onward (x:End k) : forward k (back k x)=x := by
  rcases x with ⟨c,i⟩; exact congrArg (Sigma.mk c) ((finRotate _).apply_symm_apply i)

private theorem rotates (n:ℕ) (i:Fin (n+2)) : finRotate _ i≠i := by
  by_cases h:i=Fin.last (n+1)
  · subst i; rw [finRotate_last]; intro e; have := congrArg Fin.val e; simp at this
  · intro e; have es := coe_finRotate_of_ne_last h; rw [e] at es; omega

theorem changed (x:End k) : forward k x≠x := by
  rcases x with ⟨c,i⟩
  intro e
  have eq : finRotate _ i=i := by simpa [forward,Sigma.mk.inj_iff] using e
  exact rotates _ _ eq

/-- `turn` identifies boundary components of signed copies. Its first
coordinate gives the incidence in the original graph of spaces. -/
def turn (o:End k→Bool) (x:Sheet k) : Sheet k :=
  let s := sign k o x
  let i := if s then forward k x.1 else back k x.1
  (i,(!s)^^o i)

theorem reverses (o:End k→Bool) (x:Sheet k) : sign k o (turn k o x)=!sign k o x := by
  have cancel (a b:Bool) : ((a^^b)^^b)=a := by cases a <;> cases b <;> rfl
  exact cancel _ _

theorem twice (o:End k→Bool) (x:Sheet k) : turn k o (turn k o x)=x := by
  have fst (z:Sheet k) : (turn k o z).1=(if sign k o z then forward k z.1 else back k z.1) := rfl
  have loc : (turn k o (turn k o x)).1=x.1 := by
    rw [fst,reverses,fst]
    cases sign k o x <;> simp [backward,onward]
  apply Prod.ext loc
  have sg := reverses k o (turn k o x)
  rw [reverses k o x,Bool.not_not] at sg
  unfold sign at sg
  rw [loc] at sg
  cases e:o x.1 <;> simpa [e] using sg

theorem same_circle (o:End k→Bool) (x:Sheet k) : (turn k o x).1.1=x.1.1 := by
  unfold turn
  cases sign k o x <;> rfl

theorem distinct_incidence (o:End k→Bool) (x:Sheet k) : (turn k o x).1≠x.1 := by
  unfold turn
  cases sign k o x
  · intro e
    have h := congrArg (forward k) e
    exact changed k x.1 ((onward k _).symm.trans h).symm
  · exact changed k x.1

theorem perfect (o:End k→Bool) : Function.Bijective (turn k o) :=
  ⟨Function.LeftInverse.injective (twice k o),Function.RightInverse.surjective (twice k o)⟩

#print axioms distinct_incidence
#print axioms perfect
end WellNestedWordProblem.SurfaceGraphSeams
