import WellNestedWordProblem.MalnormalSpecialQuotients.InducedTreeFibers

/-! Induced local site and wall actions project equivariantly to
the actual vertex orbits, and recover the specified local actions
on the fibres over the chosen representatives. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

noncomputable section

variable {G V W : Type} [Group G] [MulAction G V] (v : V)

def inducedVertexProjection (p : InducedFiber (W:=W) (MulAction.stabilizer G v)) : V :=
  inducedRepresentative (MulAction.stabilizer G v) p.1 • v

theorem induced_vertex_projection_moves [MulAction (MulAction.stabilizer G v) W] (g : G) (p : InducedFiber (W:=W) (MulAction.stabilizer G v)) :
    letI := inducedFiberAction (W:=W) (MulAction.stabilizer G v)
    inducedVertexProjection v (g • p)=g • inducedVertexProjection v p := by
  let _ := inducedFiberAction (W:=W) (MulAction.stabilizer G v)
  let k := inducedTransport (MulAction.stabilizer G v) g p.1
  have fix : k.val • v=v := k.property
  have product : inducedRepresentative (MulAction.stabilizer G v) (g • p.1)*k.val=g*inducedRepresentative (MulAction.stabilizer G v) p.1 := by
    change inducedRepresentative (MulAction.stabilizer G v) (g • p.1)*((inducedRepresentative (MulAction.stabilizer G v) (g • p.1))⁻¹*g*
      inducedRepresentative (MulAction.stabilizer G v) p.1)=g*inducedRepresentative (MulAction.stabilizer G v) p.1
    group
  change inducedRepresentative (MulAction.stabilizer G v) (g • p.1) • v=g • (inducedRepresentative (MulAction.stabilizer G v) p.1 • v)
  calc
    _ = inducedRepresentative (MulAction.stabilizer G v) (g • p.1) • (k.val • v) := congrArg (_ • ·) fix.symm
    _ = (inducedRepresentative (MulAction.stabilizer G v) (g • p.1)*k.val) • v := (mul_smul ..).symm
    _ = _ := by rw [product,mul_smul]

theorem induced_vertex_projection_base (w : W) : inducedVertexProjection v (inducedFiberBase (MulAction.stabilizer G v) w)=v := by
  change inducedRepresentative (MulAction.stabilizer G v) (QuotientGroup.mk 1) • v=v
  rw [induced_representative_at_one,one_smul]

theorem induced_vertex_projection_eq_base {p : InducedFiber (W:=W) (MulAction.stabilizer G v)} :
    inducedVertexProjection v p=v ↔ p.1=QuotientGroup.mk 1 := by
  constructor
  · intro h
    have fixed : inducedRepresentative (MulAction.stabilizer G v) p.1∈(MulAction.stabilizer G v) := h
    have read : (QuotientGroup.mk (inducedRepresentative (MulAction.stabilizer G v) p.1) : G⧸(MulAction.stabilizer G v))=QuotientGroup.mk 1 :=
      QuotientGroup.eq.mpr (by simpa only [mul_one] using (MulAction.stabilizer G v).inv_mem fixed)
    rwa [induced_representative_class] at read
  · intro h
    change inducedRepresentative (MulAction.stabilizer G v) p.1 • v=v
    rw [h,induced_representative_at_one,one_smul]

def inducedOriginFiberEquiv :
    W≃{u : InducedFiber (W:=W) (MulAction.stabilizer G v) // inducedVertexProjection v u=v} where
  toFun w := ⟨inducedFiberBase (MulAction.stabilizer G v) w,induced_vertex_projection_base v w⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext ((induced_vertex_projection_eq_base v).mp p.property).symm rfl)

theorem induced_origin_fiber_moves [MulAction (MulAction.stabilizer G v) W] (h : MulAction.stabilizer G v) (w : W) :
    letI := inducedFiberAction (W:=W) (MulAction.stabilizer G v)
    (inducedOriginFiberEquiv (G:=G) v (h • w)).val=h.val • (inducedOriginFiberEquiv (G:=G) v w).val :=
  (induced_fiber_base_moves (MulAction.stabilizer G v) h w).symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_vertex_projection_moves
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_origin_fiber_moves
