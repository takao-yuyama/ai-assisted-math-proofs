import WNGeometryBoundedCancellation
import WNPlaneCyclic

/-! A transporter of a member of a fixed finite set lies uniformly
near a coset of the target stabilizer. This remains true for finite
sets of generator paths in a group action on a tree. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T U : Type} [Group G] [MulAction G U] {ev : T→G}

/-- A finite collection of potential source points gives one bound
for the difference between two transporters to a common target,
modulo the target stabilizer. -/
theorem bounded_transporter_difference (m : Marking ev) (pool : Finset U) :
    ∃ R : ℕ, ∀ (a b : U), a∈pool → b∈pool →
      ∀ (x : U) (g h : G), g•a=x → h•b=x →
        ∃ k∈MulAction.stabilizer G x, (wordDistance m).d h (k*g)≤R := by
  classical
  let D := wordDistance m
  let t (a b : U) := if found : ∃ u : G, u•a=b then found.choose else 1
  let R := (pool ×ˢ pool).sup (fun p => D.d 1 (t p.1 p.2))
  refine ⟨R,?_⟩
  intro a b ha hb x g h ga hb_
  have found : ∃ u : G, u•a=b := ⟨h⁻¹*g,by rw [mul_smul,ga,←hb_,inv_smul_smul]⟩
  have rule : t a b•a=b := by simp only [t,dite_eq_left found,found.choose_spec]
  let k := h*t a b*g⁻¹
  have stabilizes : k•x=x := by
    rw [show k=h*t a b*g⁻¹ from rfl,mul_smul,mul_smul,←ga,inv_smul_smul,rule,hb_]
    exact ga.symm
  have eq : k*g=h*t a b := inv_mul_cancel_right _ _
  have step := MullerSchupp.CenterGeometry.dist_translate m.norm h 1 (t a b)
  change D.d (h*1) (h*t a b)=D.d 1 (t a b) at step
  rw [mul_one] at step
  exact ⟨k,MulAction.mem_stabilizer_iff.mpr stabilizes,by
    rw [eq,step]
    have inside : (a,b)∈pool ×ˢ pool := Finset.mem_product.mpr ⟨ha,hb⟩
    exact Finset.le_sup (f := fun p : U×U => D.d 1 (t p.1 p.2)) inside⟩

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.bounded_transporter_difference
