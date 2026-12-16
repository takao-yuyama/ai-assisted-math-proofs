import WNSurfaceGraphImmersions
/-! Choose vertex coordinates to make all edge transports on the chosen
spanning tree equal to the identity. Both orientations of each edge are
allowed. -/
namespace WellNestedWordProblem.SurfaceGraph.Spanning
open MullerSchupp.GroupTree
variable {V E P:Type} [Group P]

structure Choice (src dst:E→V) where
  tree : Rooted V
  bond : ∀x,x≠tree.root→E
  joins : ∀x (h:x≠tree.root),let e:=bond x h
    (src e=tree.parent x ∧ dst e=x) ∨ (src e=x ∧ dst e=tree.parent x)

variable {src dst:E→V} (t:Choice src dst) (advance:E→P)
noncomputable def gauge (x:V) : P := by
  classical
  exact if h:x=t.tree.root then 1 else
    gauge (t.tree.parent x) * (if src (t.bond x h)=t.tree.parent x then advance (t.bond x h) else (advance (t.bond x h))⁻¹)
termination_by t.tree.height x
decreasing_by have low := t.tree.lower x h; omega

def inTree (e:E) := ∃x,∃h:x≠t.tree.root,t.bond x h=e

theorem gauge_bond (e:E) (inT:inTree t e) : gauge t advance (src e)*advance e=gauge t advance (dst e) := by
  classical
  obtain ⟨x,h,rfl⟩ := inT
  have step := gauge.eq_1 t advance x
  rw [dite_eq_right h] at step
  rcases t.joins x h with forward|reverse
  · rw [ite_eq_left forward.1] at step
    rw [forward.1,forward.2]; exact step.symm
  · have diff : src (t.bond x h)≠t.tree.parent x := by
      rw [reverse.1]; intro same; have l := t.tree.lower x h; rw [←same] at l; omega
    rw [ite_eq_right diff] at step
    rw [reverse.1,reverse.2,step,mul_assoc,inv_mul_cancel,mul_one]

noncomputable def reduced (e:E) := gauge t advance (src e)*advance e*(gauge t advance (dst e))⁻¹
theorem spanning_one (e:E) (h:inTree t e) : reduced t advance e=1 := by
  rw [reduced,gauge_bond t advance e h,mul_inv_cancel]

end WellNestedWordProblem.SurfaceGraph.Spanning
