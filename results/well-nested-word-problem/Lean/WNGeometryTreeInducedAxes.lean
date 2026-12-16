import WNGeometryRootedPaths

/-! In a simplicial splitting, a cyclic direction which does not meet
an edge group has at most one conjugacy class in each vertex group.
If present, the full cyclic group is present. -/
namespace WellNestedWordProblem.Geometry.TreeSplitting
open MullerSchupp.GroupTree WellNestedWordProblem.Geometry.CyclicStabilizers
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G V:Type} [GroupLaw G] {D:Rooted V} (A:Action G V D)

theorem act_mul (g h:G) (v:V):A.act (g*h) v=A.act g (A.act h v):=A.mul g h v

def MissesEdges (d:G) : Prop :=
  ∀(n:Int),n≠0 → ∀x y:V,D.Adj x y → d^n∉(fixes A x ⊓ fixes A y:Subgroup G)

theorem powers_fix_unique {d:G} (noedge:MissesEdges A d) (n:Int) (hn:n≠0) {x y:V}
    (fx:d^n∈fixes A x) (fy:d^n∈fixes A y) : x=y := by
  by_contra ne
  obtain ⟨w,e,fw⟩:=fixed_edge_of_two A (d^n) ne fx fy
  exact noedge n hn x w e ⟨fx,fw⟩

theorem fixes_of_power {d:G} (noedge:MissesEdges A d) (n:Int) (hn:n≠0) {x:V}
    (fx:d^n∈fixes A x) : d∈fixes A x := by
  apply powers_fix_unique A noedge n hn _ fx
  change A.act (d^n) (A.act d x)=A.act d x
  have comm: d^n*d=d*d^n := (Commute.refl d).zpow_left n
  rw [←A.mul]; change A.act (d^n*d) x=_
  rw [comm,act_mul]; exact congrArg (A.act d) fx

theorem inverse_move (t:G) (v:V) : A.act t (A.act t⁻¹ v)=v := by
  rw [←A.mul]; change A.act (t*t⁻¹) v=v; rw [mul_inv_cancel]; exact A.unit v

theorem conjugate_fixes (t g:G) (v:V) :
    t*g*t⁻¹∈fixes A v ↔ g∈fixes A (A.act t⁻¹ v) := by
  have invert:A.act t⁻¹ (A.act t (A.act g (A.act t⁻¹ v)))=A.act g (A.act t⁻¹ v):=by
    simpa only [inv_inv] using inverse_move A t⁻¹ (A.act g (A.act t⁻¹ v))
  change A.act (t*g*t⁻¹) v=v ↔ A.act g (A.act t⁻¹ v)=A.act t⁻¹ v
  rw [act_mul,act_mul]; constructor
  · intro eq; exact invert.symm.trans (congrArg (A.act t⁻¹) eq)
  · intro eq; rw [eq]; exact inverse_move A t v

/-- If the direction is absent, every conjugate misses the vertex group.
Otherwise one representative generates the whole intersection, with no
additional double cosets and no passage to a positive power. -/
theorem induced_dichotomy {d:G} (noedge:MissesEdges A d) (v:V) :
    (∀t:G,∀n:Int,n≠0 → t*d^n*t⁻¹∉fixes A v) ∨
    ∃t:G,t*d*t⁻¹∈fixes A v ∧
      ∀u:G,∀n:Int,n≠0 → u*d^n*u⁻¹∈fixes A v → u*t⁻¹∈fixes A v := by
  classical
  by_cases empty:∀t:G,∀n:Int,n≠0 → t*d^n*t⁻¹∉fixes A v
  · exact Or.inl empty
  push Not at empty
  obtain ⟨t,k,hk,power⟩:=empty
  have present:=fixes_of_power A noedge k hk ((conjugate_fixes A t (d^k) v).mp power)
  refine Or.inr ⟨t,(conjugate_fixes A t d v).mpr present,?_⟩
  intro u n hn inside
  have other: d^n∈fixes A (A.act u⁻¹ v):=(conjugate_fixes A u _ v).mp inside
  have same:A.act t⁻¹ v=A.act u⁻¹ v:=powers_fix_unique A noedge n hn ((fixes A _).zpow_mem present n) other
  change A.act (u*t⁻¹) v=v
  rw [act_mul,same]; exact inverse_move A u v

theorem absent_of_nonelliptic {d:G} (noedge:MissesEdges A d) (none:∀x:V,A.act d x≠x) :
    ∀v:V,∀t:G,∀n:Int,n≠0 → t*d^n*t⁻¹∉fixes A v := by
  intro v t n hn mem
  exact none _ (fixes_of_power A noedge n hn ((conjugate_fixes A t _ v).mp mem))

#print axioms induced_dichotomy
#print axioms absent_of_nonelliptic
end WellNestedWordProblem.Geometry.TreeSplitting
