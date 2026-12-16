import WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
variable {G E V X:Type} [Group G] [MulAction G E] [MulAction G V] [MulAction G X]

/-- Local fixed attaching points for the stabilizers of directed edges
give a single equivariant assignment on all directed edges. -/
theorem attaching_points (q:X→V) (start:E→V)
    (move_q:∀(g:G) x,q (g•x)=g•q x) (move_start:∀(g:G) e,start (g•e)=g•start e)
    (fixed:∀e,∃x,q x=start e ∧ ∀g:G,g•e=e → g•x=x):
    ∃attach:E→X,(∀e,q (attach e)=start e) ∧ ∀(g:G) e,attach (g•e)=g•attach e:=by
  classical
  let orbit (e:E):MulAction.orbitRel.Quotient G E:=⟦e⟧
  have moves (g:G) (e:E):orbit (g•e)=orbit e:=
    Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩))
  have reach (e:E):∃g:G,g•(orbit e).out=e:=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (orbit e)).symm))
  choose c hc using reach
  choose base lies stabilizes using fixed
  let attach (e:E):=c e•base (orbit e).out
  refine ⟨attach,fun e=>?_,fun g e=>?_⟩
  · change q (c e•base (orbit e).out)=start e
    rw [move_q,lies,←move_start,hc]
  · have at_:(orbit (g•e)).out=(orbit e).out:=congrArg Quotient.out (moves g e)
    have carry:=hc (g•e)
    rw [at_] at carry
    have fixed_at:((c (g•e))⁻¹*g*c e)•(orbit e).out=(orbit e).out:=by
      rw [mul_smul,hc,mul_smul]
      exact (congrArg (fun y:E=>(c (g•e))⁻¹•y) carry.symm).trans (inv_smul_smul ..)
    have return_:=stabilizes (orbit e).out _ fixed_at
    have same:=congrArg (fun y:X=>c (g•e)•y) return_
    change c (g•e)•base (orbit (g•e)).out=g•c e•base (orbit e).out
    rw [at_]
    simpa only [←mul_smul,mul_inv_cancel_left,←mul_assoc,mul_inv_cancel,one_mul] using same.symm

#print axioms attaching_points
end WellNestedWordProblem.RelativeSurfaceMaps.TreeOfTrees
