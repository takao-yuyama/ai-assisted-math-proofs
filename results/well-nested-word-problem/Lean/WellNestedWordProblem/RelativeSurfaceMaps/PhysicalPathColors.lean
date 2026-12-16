import WellNestedWordProblem.RelativeSurfaceMaps.ReducedPhysicalPaths
import WNGraphPairPeripheralEnds
import WellNestedWordProblem.RelativeSurfaceMaps.LoopBasis

/-! Read a physical path in a free basis of the graph's loop group.
Its coordinate differs from the physical word by the two fixed tree
stems at its endpoints. -/

namespace WellNestedWordProblem.SurfaceGraph.Spanning

open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead

variable {V X : Type} {src dst : X → V} (t : Choice src dst)

/-- Collapse the tree at the level of free words on physical edges. -/
noncomputable def contractHom : FreeGroup X →* FreeGroup (NonTree t) := by
  classical
  exact FreeGroup.lift (fun e => if h : inTree t e then 1 else FreeGroup.of ⟨e,h⟩)

private theorem contractHom_dart (a : Lit X) :
    (contractHom t) (FreeGroup.mk [a]) = FreeGroup.mk (save t a) := by
  classical
  rcases a with ⟨e,b⟩
  have positive : contractHom t (FreeGroup.of e) =
      if h : inTree t e then 1 else FreeGroup.of ⟨e,h⟩ := FreeGroup.lift_apply_of
  cases b
  · change contractHom t (FreeGroup.of e)⁻¹ = _
    rw [map_inv,positive]
    by_cases h : inTree t e
    · simp only [save,dite_eq_left h,inv_one]; rfl
    · simp only [save,dite_eq_right h]; rfl
  · change contractHom t (FreeGroup.of e) = _
    rw [positive]
    by_cases h : inTree t e
    · simp only [save,dite_eq_left h]; rfl
    · simp only [save,dite_eq_right h]; rfl

theorem contractHom_read (p : Word X) :
    contractHom t (FreeGroup.mk p) = FreeGroup.mk (contract t p) := by
  induction p with
  | nil => exact (contractHom t).map_one
  | cons a p ih =>
    change contractHom t (FreeGroup.mk ([a] ++ p)) = FreeGroup.mk (save t a ++ contract t p)
    rw [← FreeGroup.mul_mk,map_mul,contractHom_dart,ih,FreeGroup.mul_mk]

end WellNestedWordProblem.SurfaceGraph.Spanning

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

variable {I E F : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (t : Choice G.src G.dst)

theorem trace_coordinate {u v : G.V} {p : Word G.E'}
    (walk : Trace G.src G.dst u p v) :
    (G.loopBasis t rfl (contractHom t (FreeGroup.mk p))).val =
      gauge t FreeGroup.of u * FreeGroup.mk p * (gauge t FreeGroup.of v)⁻¹ := by
  calc
    _ = value (fun x : NonTree t => reduced t FreeGroup.of x.val) (contract t p) := by
      rw [G.loopBasis_val,contractHom_read,mk_eval,← WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,← val_map]
      apply congrArg (fun f => value f (contract t p))
      funext e
      exact FreeGroup.lift_apply_of
    _ = _ := by
      rw [trace_eval G.src G.dst t _ walk,WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,← mk_eval]

theorem contract_loopBasis (x : FreeGroup (NonTree t)) :
    contractHom t (G.loopBasis t rfl x).val = x := by
  obtain ⟨p,walk,word⟩ := (G.loopBasis t rfl x).property
  change value FreeGroup.of p = (G.loopBasis t rfl x).val at word
  rw [WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,← mk_eval] at word
  apply (G.loopBasis t rfl).injective
  apply Subtype.ext
  rw [← word,G.trace_coordinate t walk,gauge_root,one_mul,inv_one,mul_one]

theorem contract_loop_ne_one {v : G.V} {p : Word G.E'} (walk : Trace G.src G.dst v p v)
    (live : FreeGroup.mk p ≠ 1) : contractHom t (FreeGroup.mk p) ≠ 1 := by
  intro dead
  have read := G.trace_coordinate t walk
  rw [dead,map_one] at read
  apply live
  have eq : (MulAut.conj (gauge t FreeGroup.of v)) (FreeGroup.mk p) = 1 := read.symm
  exact (MulAut.conj (gauge t FreeGroup.of v)).injective (eq.trans (map_one _).symm)

-- The alphabet of the basis expressing the two factors may differ from the tree basis.
variable [DecidableEq F]

noncomputable def pathColor (basis : FreeGroup (NonTree t) ≃* FreeGroup F)
    (side : F → Bool) (p : Word G.E') : Bool :=
  firstSide side (basis (contractHom t (FreeGroup.mk p)))

/-- In a finite graph, appending a dart to a long reduced path
does not change its first-factor colour in a freely chosen basis. -/
theorem pathColor_stable [DecidableEq G.E'] [Finite F]
    (basis : FreeGroup (NonTree t) ≃* FreeGroup F) (side : F → Bool) :
    ∃ N, ∀ {v : G.V} {p : Word G.E'}, Trace G.src G.dst t.tree.root p v →
      FreeGroup.IsReduced p → N ≤ p.length → ∀ a,
      G.pathColor t basis side (p ++ [a]) = G.pathColor t basis side p := by
  classical
  let phi := basis.toMonoidHom.comp (contractHom t)
  let iota := (G.loopGroup t.tree.root).subtype.comp
    ((G.loopBasis t rfl).toMonoidHom.comp basis.symm.toMonoidHom)
  let _ := Fintype.ofFinite G.V
  let S := Finset.univ.sup (fun v => FreeGroup.norm (gauge t FreeGroup.of v))
  obtain ⟨K,_,step⟩ := lipschitz phi
  obtain ⟨J,_,base⟩ := lipschitz iota
  refine ⟨J*K+S+1,?_⟩
  intro v p walk red far a
  have tree := G.trace_coordinate t walk
  have read : FreeGroup.mk p = iota (phi (FreeGroup.mk p)) * gauge t FreeGroup.of v := by
    have eq : iota (phi (FreeGroup.mk p)) = FreeGroup.mk p * (gauge t FreeGroup.of v)⁻¹ := by
      simpa only [iota,phi,MonoidHom.comp_apply,Subgroup.subtype_apply,MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply,gauge_root,one_mul] using tree
    rw [eq,inv_mul_cancel_right]
  have bound : p.length ≤ J * FreeGroup.norm (phi (FreeGroup.mk p)) + S := by
    calc
      _ = FreeGroup.norm (FreeGroup.mk p) := (norm_of_reduced red).symm
      _ = FreeGroup.norm (iota (phi (FreeGroup.mk p)) * gauge t FreeGroup.of v) :=
        congrArg FreeGroup.norm read
      _ ≤ _ := (FreeGroup.norm_mul_le _ _).trans
        (Nat.add_le_add (base _) (Finset.le_sup (f := fun v => FreeGroup.norm (gauge t FreeGroup.of v))
          (Finset.mem_univ v)))
  have short : FreeGroup.norm (phi (FreeGroup.mk [a])) ≤ K := by
    simpa only [mk_letter,norm_letter,Nat.mul_one] using step (FreeGroup.mk [a])
  have long : K < FreeGroup.norm (phi (FreeGroup.mk p)) := by
    by_contra! ne
    have upper := Nat.mul_le_mul_left J ne
    omega
  change firstSide side (phi (FreeGroup.mk (p ++ [a]))) = firstSide side (phi (FreeGroup.mk p))
  rw [← FreeGroup.mul_mk,map_mul]
  exact congrArg (fun head => head.elim false (fun d : Lit F => side d.1))
    (head_after _ _ (short.trans_lt long))

/-- Each basis direction is detected by long physical loops,
including after the literal path has been reduced. -/
theorem pathColor_realizes [DecidableEq G.E']
    (basis : FreeGroup (NonTree t) ≃* FreeGroup F) (side : F → Bool) (N : ℕ) (e : F) :
    ∃ p : Word G.E', Trace G.src G.dst t.tree.root p t.tree.root ∧
      FreeGroup.IsReduced p ∧ N ≤ p.length ∧ G.pathColor t basis side p = side e := by
  let loop := G.loopBasis t rfl (basis.symm (FreeGroup.of e))
  have ne : loop.val ≠ 1 := by
    intro dead
    have killed : basis.symm (FreeGroup.of e) = 1 := (G.loopBasis t rfl).injective
      (Subtype.ext (dead.trans (congrArg Subtype.val (map_one (G.loopBasis t rfl))).symm))
    exact FreeGroup.of_ne_one e (basis.symm.injective (killed.trans basis.symm.map_one.symm))
  let p := (loop.val^(N+1)).toWord
  obtain ⟨q,walk,read⟩ := (loop^(N+1)).property
  change value FreeGroup.of q = loop.val^(N+1) at read
  rw [WellNestedWordProblem.BassSerre.CyclicVertex.value_eq,← mk_eval] at read
  have traced : Trace G.src G.dst t.tree.root p t.tree.root := by
    unfold p
    rw [← read]
    exact trace_toWord G.src G.dst walk
  refine ⟨p,traced,FreeGroup.isReduced_toWord, Nat.le_trans (Nat.le_succ N) (power_length ne (N+1)),?_⟩
  have value : contractHom t loop.val = basis.symm (FreeGroup.of e) := G.contract_loopBasis t _
  change firstSide side (basis (contractHom t (FreeGroup.mk (loop.val ^ (N+1)).toWord))) = side e
  rw [FreeGroup.mk_toWord,map_pow,value,map_pow,basis.apply_symm_apply]
  simp [firstSide,FreeGroup.toWord_of_pow,List.replicate_succ]

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.SurfaceGraph.Spanning.contractHom_read
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.trace_coordinate
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.pathColor_stable
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.pathColor_realizes
