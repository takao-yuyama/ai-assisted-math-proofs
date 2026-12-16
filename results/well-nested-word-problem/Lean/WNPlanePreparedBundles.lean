import WNPlaneGoodBlocks

/-! Independent block variables retain the finite-index normalization.
Two projections on distinct variables can agree virtually up to conjugacy
only if their ranges are finite. -/
namespace WNPlane.VirtualCentralizer
open WellNestedWordProblem.PathCoefficients.Families
variable {G:Type} [Group G]

def projection (b:Bundle G) (j:b.Labels) : b.Points→*G :=
  ((b.block j.1).proj j.2).comp (Pi.evalMonoidHom (fun i => (b.block i).carrier) j.1)

@[simp] theorem projection_apply (b:Bundle G) (j:b.Labels) (x:b.Points) :
    projection b j x=(b.block j.1).proj j.2 (x j.1) := rfl

theorem projection_range (b:Bundle G) (j:b.Labels) : (projection b j).range=((b.block j.1).proj j.2).range := by
  classical
  ext t
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x j.1,rfl⟩
  · rintro ⟨x,rfl⟩; exact ⟨Pi.mulSingle j.1 x,by simp⟩

theorem bundle_prepared (b:Bundle G) (all:∀v,Good (b.block v)) : Prepared (projection b) := by
  classical
  constructor
  · intro j sm
    rw [projection_range] at sm
    rcases (all j.1).small j.2 sm with tr|⟨a,ia,inA⟩
    · exact Or.inl (fun x _ => tr (x j.1) (Subgroup.mem_top _))
    · exact Or.inr ⟨a,ia,fun x _ => inA (x j.1) (Subgroup.mem_top _)⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ large a c fi
    rw [projection_range] at large
    let row := fun k => (b.block k).carrier
    let put := MonoidHom.mulSingle row i
    let E := (twist a (projection b ⟨i,u⟩)).eqLocus (twist c (projection b ⟨j,v⟩))
    let _ : E.FiniteIndex := fi
    let H := E.comap put
    let hi : H.FiniteIndex := inferInstance
    by_cases same : i=j
    · subst j
      have sub : H≤(twist a ((b.block i).proj u)).eqLocus (twist c ((b.block i).proj v)) := by
        intro x hx
        change a*((b.block i).proj u ((Pi.mulSingle i x) i))*a⁻¹=c*((b.block i).proj v ((Pi.mulSingle i x) i))*c⁻¹ at hx
        change a*((b.block i).proj u x)*a⁻¹=c*((b.block i).proj v x)*c⁻¹
        simpa using hx
      have equal := (all i).large u v large a c (Subgroup.finiteIndex_of_le sub)
      apply MonoidHom.ext
      intro x; exact DFunLike.congr_fun equal (x i)
    · let f := (b.block i).proj u
      have sub : H ≤ f.ker := by
        intro x hx
        change a*(f ((Pi.mulSingle i x) i))*a⁻¹=c*((b.block j).proj v ((Pi.mulSingle i x) j))*c⁻¹ at hx
        have eq : a*f x*a⁻¹=1 := by simpa [Pi.mulSingle_eq_of_ne (Ne.symm same)] using hx
        change f x=1
        simpa [mul_assoc] using congrArg (fun t => a⁻¹*t*a) eq
      let _ : f.ker.FiniteIndex := Subgroup.finiteIndex_of_le sub
      let _ : Finite f.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
      exact False.elim (large (inferInstanceAs (Group.IsVirtuallyCyclic f.range)))

#print axioms bundle_prepared
end WNPlane.VirtualCentralizer
