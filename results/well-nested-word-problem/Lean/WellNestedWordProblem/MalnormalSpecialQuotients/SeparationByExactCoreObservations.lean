import WellNestedWordProblem.MalnormalSpecialQuotients.ExactCorePortPairing
import WellNestedWordProblem.MalnormalSpecialQuotients.BasedTreeObservations
import WellNestedWordProblem.MalnormalSpecialQuotients.SingleEdgeAcylindricity

/-! For the subgroup separating cover it suffices that the
observations agree on the equality relation at the seam.
The full equivariant pairing is produced by regular completion. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
noncomputable section

variable {G V U Z : Type} [Group G] [MulAction G V] [MulAction G Z] [Finite U]
variable {X : SimpleGraph V}

set_option maxHeartbeats 850000 in
theorem separate_subgroup_from_exact_regular_core_observations
    (tree : X.IsTree)
    (moves : ∀ g : G,∀ {v w},X.Adj v w→X.Adj (g • v) (g • w))
    (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ v w,X.Adj v w→Cross G a b v w)
    (act : G→V→Equiv.Perm U) (identity : ∀ v,act 1 v=1)
    (product : ∀ g h v,act (g*h) v=act g (h • v)*act h v)
    (same : ∀ (g : edgeGroup G a b),act g.val a=1↔act g.val b=1)
    (freeA : ∀ (g : edgeGroup G a b) x,act g.val a x=x → act g.val a=1)
    (freeB : ∀ (g : edgeGroup G a b) x,act g.val b x=x → act g.val b=1)
    (visible : V→Z→Prop) (observed : V→Z→U)
    (invariant : ∀ (g : G) v z,visible (g • v) (g • z) ↔ visible v z)
    (natural : ∀ (g : G) v z,visible v z → observed (g • v) (g • z)=act g v (observed v z))
    (reflect : ∀ z z',visible a z → visible b z → visible a z' → visible b z'→
      (observed b z=observed b z'↔observed a z=observed a z'))
    (K : Subgroup G) (g : G) (c : Z) (known : visible a c)
    (lifted : ∀ h∈K,∃ p : X.Walk a (h • a),∀ v∈p.support,visible v (h • c))
    (path : X.Walk a (g • a)) (visiblePath : ∀ v∈path.support,visible v (g • c))
    (different : ∀ h∈K,observed a (g • c)≠observed a (h • c)) :
    ∃ N : FiniteIndexNormalSubgroup G,SeparateIn N (K : Set G) g := by
  let E := edgeGroup G a b
  let P := {z : Z // visible a z ∧ visible b z}
  have fixA (h : E) : h.val • a=a := h.property.1
  have fixB (h : E) : h.val • b=b := h.property.2
  let eP : MulAction E P := {
    smul := fun h z=>⟨h.val • z.val,by
      have first := (invariant h.val a z.val).mpr z.property.1
      have last := (invariant h.val b z.val).mpr z.property.2
      rw [fixA h] at first
      rw [fixB h] at last
      exact ⟨first,last⟩⟩
    one_smul := fun z=>Subtype.ext (one_smul G z.val)
    mul_smul := fun h k z=>Subtype.ext (mul_smul h.val k.val z.val) }
  let _ := eP
  let ρ : E→*Equiv.Perm U := {
    toFun h := act h.val b
    map_one' := identity b
    map_mul' := fun h k=>by change act (h.val*k.val) b=_; rw [product,fixB k] }
  let σ : E→*Equiv.Perm U := {
    toFun h := act h.val a
    map_one' := identity a
    map_mul' := fun h k=>by change act (h.val*k.val) a=_; rw [product,fixA k] }
  let W₁ : Type := U
  let W₂ : Type := U
  let α : MulAction E W₁ := MulAction.compHom U ρ
  let β : MulAction E W₂ := MulAction.compHom U σ
  have readsL (h : E) : @MulAction.toPermHom E W₁ _ α h=ρ h := Equiv.ext (fun _=>rfl)
  have readsR (h : E) : @MulAction.toPermHom E W₂ _ β h=σ h := Equiv.ext (fun _=>rfl)
  have match' : (@MulAction.toPermHom E W₁ _ α).ker=(@MulAction.toPermHom E W₂ _ β).ker := by
    ext h
    simp only [MonoidHom.mem_ker,readsL,readsR]
    exact (same h).symm
  have left (h : E) (x : P) : observed b (h • x).val=ρ h (observed b x.val) := by
    change observed b (h.val • x.val)=_
    have read := natural h.val b x.val x.property.2
    rw [fixB h] at read
    exact read
  have right (h : E) (x : P) : observed a (h • x).val=σ h (observed a x.val) := by
    change observed a (h.val • x.val)=_
    have read := natural h.val a x.val x.property.1
    rw [fixA h] at read
    exact read
  -- Keep the two actions separate in the application of the pairing lemma.
  obtain ⟨join,intertwines,reads⟩ := @exact_core_ports_extend E P W₁ W₂ _ eP
    α β
    (fun x=>observed b x.val) (fun x=>observed a x.val) left right inferInstance inferInstance
    (fun x y=>reflect x.val y.val x.property.1 x.property.2 y.property.1 y.property.2)
    match'
    (fun h x hx=>by
      change @MulAction.toPermHom E W₁ _ α h=1
      rw [readsL]
      exact freeB h x hx)
    (fun h x hx=>by
      change @MulAction.toPermHom E W₂ _ β h=1
      rw [readsR]
      exact freeA h x hx) rfl
  have compatibility (h : G) (ha : h • a=a) (hb : h • b=b) :
      (join : Equiv.Perm U)*act h b=act h a*(join : Equiv.Perm U) :=
    Equiv.ext (intertwines (⟨h,ha,hb⟩ : E))
  exact separates_subgroup_by_tree_observations tree moves safe edge one act identity product
    (join : Equiv.Perm U) compatibility visible observed invariant natural
    (fun z ha hb=>reads ⟨z,ha,hb⟩) K g c known lifted path visiblePath different

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.separate_subgroup_from_exact_regular_core_observations
