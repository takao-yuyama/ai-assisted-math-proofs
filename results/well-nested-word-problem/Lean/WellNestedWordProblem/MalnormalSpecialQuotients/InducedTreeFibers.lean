import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber

/-! Induce a vertex-stabilizer action on a local wall or site
family to the corresponding vertex orbit of the full tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

noncomputable section

variable {G V W : Type} [Group G] (H : Subgroup G) [MulAction H W]

abbrev InducedFiber := (G⧸H)×W

def inducedRepresentative (q : G⧸H) : G := by
  classical
  exact if q=QuotientGroup.mk (1 : G) then 1 else q.out

theorem induced_representative_class (q : G⧸H) : QuotientGroup.mk (inducedRepresentative H q)=q := by
  classical
  unfold inducedRepresentative
  split
  · exact ‹q=QuotientGroup.mk (1 : G)›.symm
  · exact Quotient.out_eq q

theorem induced_representative_at_one : inducedRepresentative H (QuotientGroup.mk (1 : G))=1 := by
  classical
  simp [inducedRepresentative]

def inducedTransport (g : G) (q : G⧸H) : H :=
  ⟨(inducedRepresentative H (g • q))⁻¹*g*inducedRepresentative H q,by
    have eq : QuotientGroup.mk (inducedRepresentative H (g • q))=
        (QuotientGroup.mk (g*inducedRepresentative H q) : G⧸H) := by
      rw [induced_representative_class]
      change g • q=g • (QuotientGroup.mk (inducedRepresentative H q) : G⧸H)
      rw [induced_representative_class]
    simpa only [mul_assoc] using QuotientGroup.eq.mp eq⟩

theorem induced_transport_one (q : G⧸H) : inducedTransport H 1 q=1 := by
  apply Subtype.ext
  change (inducedRepresentative H ((1 : G) • q))⁻¹*1*inducedRepresentative H q=1
  rw [one_smul,mul_one,inv_mul_cancel]

theorem induced_transport_mul (g h : G) (q : G⧸H) :
    inducedTransport H (g*h) q=inducedTransport H g (h • q)*inducedTransport H h q := by
  apply Subtype.ext
  change (inducedRepresentative H ((g*h) • q))⁻¹*(g*h)*inducedRepresentative H q=
    ((inducedRepresentative H (g • h • q))⁻¹*g*inducedRepresentative H (h • q))*
    ((inducedRepresentative H (h • q))⁻¹*h*inducedRepresentative H q)
  rw [mul_smul]
  group

@[instance_reducible] def inducedFiberAction : MulAction G (InducedFiber (W:=W) H) where
  smul g p := (g • p.1,inducedTransport H g p.1 • p.2)
  one_smul p := Prod.ext (one_smul _ _) (by
    change inducedTransport H 1 p.1 • p.2=p.2
    rw [induced_transport_one,one_smul])
  mul_smul g h p := Prod.ext (mul_smul _ _ _) (by
    change inducedTransport H (g*h) p.1 • p.2=inducedTransport H g (h • p.1) • (inducedTransport H h p.1 • p.2)
    rw [induced_transport_mul,mul_smul])

def inducedFiberBase (w : W) : InducedFiber (W:=W) H := (QuotientGroup.mk 1,w)

theorem induced_fiber_base_moves (h : H) (w : W) :
    letI := inducedFiberAction (W:=W) H
    h.val • inducedFiberBase H w=inducedFiberBase H (h • w) := by
  let _ := inducedFiberAction (W:=W) H
  let q : G⧸H := QuotientGroup.mk 1
  have fixes : h.val • q=q := by
    change (QuotientGroup.mk (h.val*1) : G⧸H)=QuotientGroup.mk 1
    rw [mul_one]
    exact QuotientGroup.eq.mpr (by rw [mul_one]; exact H.inv_mem h.property)
  have read : inducedTransport H h.val q=h := by
    apply Subtype.ext
    change (inducedRepresentative H (h.val • q))⁻¹*h.val*inducedRepresentative H q=h.val
    rw [fixes,show inducedRepresentative H q=1 from induced_representative_at_one H,inv_one,one_mul,mul_one]
  exact Prod.ext fixes (congrArg (· • w) read)

theorem induced_fiber_base_stabilizer (w : W) :
    letI := inducedFiberAction (W:=W) H
    MulAction.stabilizer G (inducedFiberBase H w)=(MulAction.stabilizer H w).map H.subtype := by
  let _ := inducedFiberAction (W:=W) H
  ext g
  constructor
  · intro hit
    have fixed : g • inducedFiberBase H w=inducedFiberBase H w := hit
    have eq : (QuotientGroup.mk (g*1) : G⧸H)=QuotientGroup.mk 1 := congrArg Prod.fst fixed
    rw [mul_one] at eq
    have inside : g∈H := by
      have h := H.inv_mem (QuotientGroup.eq.mp eq)
      rwa [mul_one,inv_inv] at h
    let h : H := ⟨g,inside⟩
    have read := induced_fiber_base_moves H h w
    exact ⟨h,congrArg Prod.snd (read.symm.trans fixed),rfl⟩
  · rintro ⟨h,hh,rfl⟩
    have fixed : h • w=w := hh
    change h.val • inducedFiberBase H w=inducedFiberBase H w
    rw [induced_fiber_base_moves H, fixed]

theorem induced_fiber_has_orbit_bank
    (bank : HasOrbitBank (⊤ : Subgroup H) (Set.univ : Set W)) :
    letI := inducedFiberAction (W:=W) H
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (InducedFiber (W:=W) H)) := by
  let _ := inducedFiberAction (W:=W) H
  obtain ⟨I,finite,u,read⟩ := bank
  refine ⟨I,finite,inducedFiberBase H ∘ u,?_⟩
  apply Set.eq_univ_of_forall
  rintro ⟨q,w⟩
  obtain ⟨i,h,atW⟩ := read.symm ▸ Set.mem_univ w
  let g := inducedRepresentative H q
  have atQ : g • (QuotientGroup.mk (1:G) : G⧸H)=q := by
    change (QuotientGroup.mk (g*1) : G⧸H)=q
    rw [mul_one]
    exact induced_representative_class H q
  have travel : inducedTransport H g (QuotientGroup.mk (1 : G))=1 := by
    apply Subtype.ext
    change (inducedRepresentative H (g • (QuotientGroup.mk (1:G) : G⧸H)))⁻¹*g*
      inducedRepresentative H (QuotientGroup.mk (1 : G))=1
    rw [atQ,induced_representative_at_one,mul_one]
    exact inv_mul_cancel g
  have target : g • inducedFiberBase H w=(q,w) := Prod.ext atQ (by
    change inducedTransport H g (QuotientGroup.mk (1:G)) • w=w
    rw [travel,one_smul])
  refine ⟨i,⟨g*h.val.val,Subgroup.mem_top _⟩,?_⟩
  change (g*h.val.val) • inducedFiberBase H (u i)=(q,w)
  rw [mul_smul,induced_fiber_base_moves,atW]
  exact target

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_fiber_base_stabilizer
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_fiber_has_orbit_bank
