import WNSurfaceGraphAffinePeriods
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.EquivFin
namespace WellNestedWordProblem.SurfaceGraph.Degree
open WellNestedWordProblem.SurfaceGraph.Degree.Spectrum
variable {I F:Type} [DecidableEq I] [Field F]

structure Cycle (I:Type) where
  next : Equiv.Perm I
  moves : ∀i,next i≠i
  apart : ∀i,next (next i)≠i

variable (C:Cycle I) (z:I→F)
def wt (i:I) := 2+z i+(z i)⁻¹
def prev (i:I) := C.next.symm i
theorem prev_ne (i:I) : prev C i≠i := by
  intro eq; exact C.moves i ((congrArg C.next eq).symm.trans (C.next.apply_symm_apply i))
theorem sides (i:I) : prev C i≠C.next i := by
  intro eq; exact C.apart i ((congrArg C.next eq).symm.trans (C.next.apply_symm_apply i))

def changeAt (i:I) (w:I→F) : I→F :=
  Function.update w i (-w i+wt z (prev C i)*w (prev C i)+w (C.next i))

theorem change_self (i:I) (w:I→F) : changeAt C z i w i=-w i+wt z (prev C i)*w (prev C i)+w (C.next i) := Function.update_self ..
theorem change_other {i j:I} (h:j≠i) (w:I→F) : changeAt C z i w j=w j := Function.update_of_ne h ..
theorem change_twice (i:I) (w:I→F) : changeAt C z i (changeAt C z i w)=w := by
  funext j; by_cases eq:j=i
  · subst j; rw [change_self,change_self,change_other C z (prev_ne C i),change_other C z (C.moves i)]; ring
  · rw [change_other C z eq,change_other C z eq]

def refl (i:I) : Equiv.Perm (I→F) := ⟨changeAt C z i,changeAt C z i,change_twice C z i,change_twice C z i⟩
def pair (i:I) := refl C z i * refl C z (C.next i)

theorem outside (i j:I) (hi:j≠i) (hj:j≠C.next i) (w:I→F) : pair C z i w j=w j := by
  change changeAt C z i (changeAt C z (C.next i) w) j=w j
  rw [change_other C z hi,change_other C z hj]

def leftBias (i:I) (w:I→F) := wt z (prev C i)*w (prev C i)
def rightBias (i:I) (w:I→F) := w (C.next (C.next i))
theorem left_fixed (i:I) (w:I→F) : leftBias C z i (pair C z i w)=leftBias C z i w := by
  rw [leftBias,outside C z _ _ (prev_ne C i) (sides C i)]; rfl
theorem right_fixed (i:I) (w:I→F) : rightBias C i (pair C z i w)=rightBias C i w :=
  outside C z _ _ (C.apart i) (C.moves _) _

theorem right_update (i:I) (w:I→F) : pair C z i w (C.next i)= -w (C.next i)+wt z i*w i+rightBias C i w := by
  change changeAt C z i (changeAt C z (C.next i) w) _=_
  rw [change_other C z (C.moves i),change_self,prev,Equiv.symm_apply_apply]; rfl

theorem left_update (i:I) (w:I→F) : pair C z i w i= -w i+pair C z i w (C.next i)+leftBias C z i w := by
  change changeAt C z i (changeAt C z (C.next i) w) i=_
  rw [change_self,change_other C z (C.moves i).symm,change_other C z (sides C i),change_self,right_update]
  simp only [leftBias,rightBias,prev,Equiv.symm_apply_apply]; ring

def coord (q:F) (i:I) (w:I→F) := form q (w i) (w (C.next i))
def constTerm (q:F) (i:I) (w:I→F) := bias q (leftBias C z i w) (rightBias C i w)
theorem constant (q:F) (i:I) (w:I→F) : constTerm C z q i (pair C z i w)=constTerm C z q i w := by
  simp only [constTerm,left_fixed,right_fixed]

theorem recurrence {q:F} (nz:q≠0) (i:I) (trace:wt z i=2+q+q⁻¹) (w:I→F) :
    coord C q i (pair C z i w)=q*coord C q i w+constTerm C z q i w := by
  unfold coord constTerm
  rw [left_update,right_update,trace]
  exact pair_step nz .. 

theorem exact_period (i:I) (nz:z i≠0) (distinct:z i≠(z i)⁻¹) (n:ℕ) :
    (pair C z i)^n=1 ↔ (z i)^n=1 := by
  have ne:z i≠1 := fun e=>distinct (by rw [e,inv_one])
  have invne:(z i)⁻¹≠1 := by simpa using ne
  have trace : wt z i=2+(z i)⁻¹+((z i)⁻¹)⁻¹ := by simp [wt,add_comm,add_left_comm]
  constructor
  · intro e
    let w : I→F := Function.update (fun _=>0) (C.next i) 1
    apply detects _ ne _ _ (constant C z (z i) i) (recurrence C z nz i rfl) w _ _ e
    · simp [w,coord,form,Ne.symm (C.moves i)]
    · simp [w,constTerm,bias,leftBias,rightBias,sides C i,C.moves (C.next i)]
  · intro e; ext w j
    have keep := preserved _ ne _ _ (constant C z _ i) (recurrence C z nz i rfl) e w
    have other := preserved _ invne _ _ (constant C z _ i)
      (recurrence C z (inv_ne_zero nz) i trace) (show ((z i)⁻¹)^n=1 by rw [inv_pow,e,inv_one]) w
    have values := coordinates distinct keep other
    by_cases h:j=i
    · subst j; exact values.1
    by_cases h':j=C.next i
    · subst j; exact values.2
    · exact invariant_pow _ (fun w:I→F=>w j) (outside C z i j h h') n w

#print axioms exact_period
end WellNestedWordProblem.SurfaceGraph.Degree
