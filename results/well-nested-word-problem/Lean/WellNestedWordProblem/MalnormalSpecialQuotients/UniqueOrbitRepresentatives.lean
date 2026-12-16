import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber

/-! Remove repetitions from a finite orbit bank without
changing the represented invariant set. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

variable {G V : Type} [Group G] [MulAction G V]
variable {H : Subgroup G} {S : Set V}

theorem orbit_bank_with_distinct_orbits (bank : HasOrbitBank H S) :
    ∃ (I : Type) (_ : Finite I) (r : I → V),orbitBank H r=S ∧
      ∀ i j (h : H),h.val • r i=r j → i=j := by
  classical
  obtain ⟨J,fin,u,read⟩ := bank
  let _ : Finite J := fin
  let q : V → Quotient (MulAction.orbitRel H V) := Quotient.mk _
  let I := Set.range (q ∘ u)
  have finI : I.Finite := Set.finite_range _
  let r (i : I) := u i.property.choose
  have under (i : I) : q (r i)=i.val := i.property.choose_spec
  refine ⟨I,finI.to_subtype,r,?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro v ⟨i,h,eq⟩
      rw [←read]
      exact ⟨i.property.choose,h,eq⟩
    · intro v hv
      obtain ⟨j,h,eq⟩ := read.symm ▸ hv
      let i : I := ⟨q (u j),⟨j,rfl⟩⟩
      have coincide : q (r i)=q (u j) := under i
      obtain ⟨k,move⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact coincide.symm))
      exact ⟨i,h*k,by change (h.val*k.val) • r i=v; rw [mul_smul]; exact (congrArg (h.val • ·) move).trans eq⟩
  · intro i j h eq
    apply Subtype.ext
    exact (under i).symm.trans ((Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨h,eq⟩))).symm.trans (under j))

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.orbit_bank_with_distinct_orbits
