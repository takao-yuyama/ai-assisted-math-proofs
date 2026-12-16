import WNGeometryBoundaryAction
import WNGeometryAxisEnds

/-! An exceptional boundary point really is fixed by a conjugate of the
peripheral generator. After choosing an orientation it is tracked by the
positive powers of that infinite-order element at the identity. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem fixed_shadow (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p:Boundary (wordDistance m) (1:G)) {b:G} (bi:Function.Injective (fun z:Int=>b^z))
    (left:Shadows m (repr p) (fun n=>b^n)) : move m C hyp b p=p := by
  let O := wordDistance m
  let q := move m C hyp b p
  have shifted : Shadows m (repr q) (fun n=>b^n) := by
    obtain ⟨W,witness⟩ := left
    let B := 3*O.d 1 b+3*C
    refine ⟨B+W+O.d 1 b,?_⟩
    intro n
    obtain ⟨i,close⟩ := witness n
    have t : O.d ((repr q).pt i) (b*(repr p).pt i)≤B := moved_track m C hyp b p i
    have f : O.d (b*(repr p).pt i) (b*b^n)≤W := by rw [translated m b ((repr p).pt i) (b^n)]; exact close
    have step : O.d (b*b^n) (b^n)=O.d 1 b := by
      rw [←pow_succ',pow_succ,O.symm]; simpa using translated m (b^n) 1 b
    exact ⟨i,(O.triangle _ (b*b^n) _).trans (Nat.add_le_add ((O.triangle ..).trans (Nat.add_le_add t f)) step.le)⟩
  have inj : Function.Injective (fun n:Nat=>b^n) := by intro i j h; exact_mod_cast (bi (by simpa using h) : (i:Int)=j)
  have eq := shadow_unique m C hyp _ inj shifted left
  exact (point_repr q).symm.trans ((Quotient.sound (s:=equivalence O 1) eq).trans (point_repr p))

def axisGenerator (g a:G) (sign:Bool) : G := MulAut.conj g (if sign then a⁻¹ else a)

theorem tracks_axis_generator (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p:Boundary (wordDistance m) (1:G)) (g a:G) (sign:Bool)
    (inject:Function.Injective (fun z:Int=>a^z)) (shadow:Shadows m (repr p) (axis g a sign)) :
    let b:=axisGenerator g a sign
    Function.Injective (fun z:Int=>b^z) ∧ Shadows m (repr p) (fun n=>b^n) ∧ move m C hyp b p=p := by
  let O := wordDistance m
  let d := if sign then a⁻¹ else a
  let c := MulAut.conj g
  let b := c d
  have same (n:Nat) : axis g a sign n=b^n*g := by
    change g*a^(if sign then -(n:Int) else (n:Int))=(c d)^n*g
    rw [←map_pow]
    change _=(g*d^n*g⁻¹)*g
    simp only [mul_assoc,inv_mul_cancel,mul_one]
    cases sign <;> simp [d]
  have dinj : Function.Injective (fun z:Int=>d^z) := by
    intro i j h; cases sign <;> simp [d] at h
    · exact inject h
    · exact inject h
  have bi : Function.Injective (fun z:Int=>b^z) := by
    intro i j h; apply dinj; apply c.injective; simpa only [map_zpow] using h
  have left : Shadows m (repr p) (fun n=>b^n) := by
    obtain ⟨W,witness⟩ := shadow
    refine ⟨W+O.d 1 g,?_⟩
    intro n
    obtain ⟨i,close⟩ := witness n; rw [same n] at close
    have offset : O.d (b^n*g) (b^n)=O.d 1 g := by rw [O.symm]; simpa using translated m (b^n) 1 g
    exact ⟨i,(O.triangle ..).trans (Nat.add_le_add close offset.le)⟩
  refine ⟨bi,left,?_⟩
  exact fixed_shadow m C hyp p bi left

theorem conjugate_axis (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p:Boundary (wordDistance m) (1:G)) (g a:G) (sign:Bool)
    (inject:Function.Injective (fun z:Int=>a^z)) (shadow:Shadows m (repr p) (axis g a sign)) :
    ∃b:G,Function.Injective (fun z:Int=>b^z) ∧ Shadows m (repr p) (fun n=>b^n) ∧
      move m C hyp b p=p :=
  ⟨axisGenerator g a sign,tracks_axis_generator m C hyp p g a sign inject shadow⟩

#print axioms conjugate_axis
end WellNestedWordProblem.Geometry.RayBoundary
