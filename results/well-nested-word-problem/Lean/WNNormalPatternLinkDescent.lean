import WNNormalPatternLinkCrossing
import Mathlib.Algebra.BigOperators.Finprod

/-! Summing a finite vertex potential over fibers descends the crossing
of a lifted link to the corresponding crossing in a quotient cover. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WNExternal.OpenAI.Polyhedron.Voltage (rightAct rightAct_mul rightAct_one)

variable {V G A B : Type} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A] [MulAction Gᵐᵒᵖ B]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable (π : A → B) (equivariant : ∀ (g : G) (s : A),
  π (rightAct g s) = rightAct g (π s))

private def projectVertex (x : V × A) : V × B := (x.1,π x.2)

include equivariant in
private theorem project_adj {x y : V × A} (adj : (v.sheetGraph A).Adj x y) :
    (v.sheetGraph B).Adj (projectVertex π x) (projectVertex π y) :=
  ⟨adj.1,(equivariant _ _).symm.trans (congrArg π adj.2)⟩

private def projectNeighbors (x : V × A) :
    (v.sheetGraph A).neighborSet x ≃ (v.sheetGraph B).neighborSet (projectVertex π x) where
  toFun y := ⟨projectVertex π y.val,project_adj π equivariant y.property⟩
  invFun y := ⟨(y.val.1,rightAct (v.value x.1 y.val.1) x.2),y.property.1,rfl⟩
  left_inv y := Subtype.ext (Prod.ext rfl y.property.2)
  right_inv y := Subtype.ext (Prod.ext rfl ((equivariant _ _).trans y.property.2))

/-- Every sheet map induces an isomorphism between a link and the link of
its projection. A direction is determined by the base edge at the apex. -/
private noncomputable def projectLink (x : V × A) :
    linkGraph v x ≃g linkGraph v (projectVertex π x) where
  toEquiv := (neighborEquivLink x).symm.trans ((projectNeighbors π equivariant x).trans
    (neighborEquivLink (projectVertex π x)))
  map_rel_iff' := by
    intro e f
    obtain ⟨y,rfl⟩ := (neighborEquivLink x).surjective e
    obtain ⟨z,rfl⟩ := (neighborEquivLink x).surjective f
    change (linkGraph v (projectVertex π x)).Adj
      (neighborEquivLink _ (projectNeighbors π equivariant x ((neighborEquivLink x).symm
        (neighborEquivLink x y))))
      (neighborEquivLink _ (projectNeighbors π equivariant x ((neighborEquivLink x).symm
        (neighborEquivLink x z)))) ↔ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,neighborEquivLink_adj,neighborEquivLink_adj]
    rfl

private theorem project_direction {x y : V × A} (C : (linkGraph v x).ConnectedComponent)
    (xy : (v.sheetGraph A).Adj x y) :
    y ∈ linkDirections C ↔ projectVertex π y ∈ linkDirections
      ((projectLink π equivariant x).connectedComponentEquiv C) := by
  let φ := projectLink (v := v) π equivariant x
  have map := project_adj π equivariant xy
  have image : φ (neighborEquivLink x ⟨y,xy⟩) =
      neighborEquivLink (projectVertex π x) ⟨projectVertex π y,map⟩ := by
    change neighborEquivLink _ (projectNeighbors π equivariant x
      ((neighborEquivLink x).symm (neighborEquivLink x ⟨y,xy⟩))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [mem_linkDirections C xy, mem_linkDirections _ map, ← image]
  exact (ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := φ)).symm

private theorem project_crossing_from_apex {x y : V × A}
    (C : (linkGraph v x).ConnectedComponent) (xy : (v.sheetGraph A).Adj x y) :
    linkCrossing x (linkDirections C) x y =
      linkCrossing (projectVertex π x)
        (linkDirections ((projectLink π equivariant x).connectedComponentEquiv C))
          (projectVertex π x) (projectVertex π y) := by
  have iff := project_direction π equivariant C xy
  have ne := (project_adj π equivariant xy).ne.symm
  have value : cutValue (linkDirections C) y = cutValue
      (linkDirections ((projectLink π equivariant x).connectedComponentEquiv C)) (projectVertex π y) := by
    by_cases hy : y ∈ linkDirections C
    · simp only [cutValue, ite_eq_left hy, ite_eq_left (iff.mp hy)]
    · have hz := mt iff.mpr hy
      simp only [cutValue, ite_eq_right hy, ite_eq_right hz]
  simp [linkCrossing,xy.ne.symm,ne,value]

section Fiber

variable {X Y : Type} (f : X → Y)

private noncomputable def fiberSum (height : X → ℤ) (y : Y) : ℤ :=
  ∑ᶠ p : {x // f x = y}, height p.val

private theorem fiberSum_finite (height : X → ℤ) (finite : height.HasFiniteSupport) :
    (fiberSum f height).HasFiniteSupport := by
  apply (finite.image f).subset
  intro y nonzero
  by_contra outside
  apply nonzero
  apply finsum_eq_zero_of_forall_eq_zero
  intro p
  by_contra hp
  exact outside ⟨p.val,hp,p.property⟩

private theorem fiberSum_two_ends (height : X → ℤ) (finite : height.HasFiniteSupport) {y z : Y}
    (e : {x // f x = y} ≃ {x // f x = z}) :
    fiberSum f height z - fiberSum f height y =
      ∑ᶠ p : {x // f x = y}, (height (e p).val - height p.val) := by
  have left : (fun p : {x // f x = y} => height p.val).HasFiniteSupport :=
    finite.preimage Subtype.val_injective.injOn
  have right : (fun p : {x // f x = y} => height (e p).val).HasFiniteSupport :=
    finite.preimage (Subtype.val_injective.comp e.injective).injOn
  have map := finsum_comp_equiv e (f := fun q => height q.val)
  rw [finsum_sub_distrib right left, map]
  rfl

end Fiber

private def edgeFiberEquiv {y z : V × B} (yz : (v.sheetGraph B).Adj y z) :
    {p : V × A // projectVertex π p = y} ≃ {p : V × A // projectVertex π p = z} where
  toFun p := ⟨(z.1,rightAct (v.value y.1 z.1) p.val.2),Prod.ext rfl (by
    change π (rightAct (v.value y.1 z.1) p.val.2) = z.2
    rw [equivariant, show π p.val.2 = y.2 from congrArg Prod.snd p.property]
    exact yz.2)⟩
  invFun q := ⟨(y.1,rightAct (v.value z.1 y.1) q.val.2),Prod.ext rfl (by
    change π (rightAct (v.value z.1 y.1) q.val.2) = y.2
    rw [equivariant, show π q.val.2 = z.2 from congrArg Prod.snd q.property]
    exact yz.symm.2)⟩
  left_inv p := Subtype.ext (Prod.ext (congrArg Prod.fst p.property).symm (by
    change rightAct (v.value z.1 y.1) (rightAct (v.value y.1 z.1) p.val.2) = p.val.2
    rw [← rightAct_mul, v.reverse yz.1.2, mul_inv_cancel, rightAct_one]))
  right_inv q := Subtype.ext (Prod.ext (congrArg Prod.fst q.property).symm (by
    change rightAct (v.value y.1 z.1) (rightAct (v.value z.1 y.1) q.val.2) = q.val.2
    rw [← rightAct_mul, v.reverse yz.1.2, inv_mul_cancel, rightAct_one]))

private theorem edgeFiber_adj {y z : V × B} (yz : (v.sheetGraph B).Adj y z)
    (p : {p : V × A // projectVertex π p = y}) :
    (v.sheetGraph A).Adj p.val (edgeFiberEquiv π equivariant yz p).val := by
  have base : p.val.1 = y.1 := congrArg Prod.fst p.property
  exact ⟨base.symm ▸ yz.1, by rw [base]; rfl⟩

private theorem linkCrossing_finsum {x : V × A}
    (C : (linkGraph v x).ConnectedComponent) (k : ℤ) {y z : V × B} (yz : (v.sheetGraph B).Adj y z) :
    let C' := (projectLink π equivariant x).connectedComponentEquiv C
    (∑ᶠ p : {p : V × A // projectVertex π p = y},
      k * linkCrossing x (linkDirections C) p.val (edgeFiberEquiv π equivariant yz p).val) =
      k * linkCrossing (projectVertex π x) (linkDirections C') y z := by
  let x' := projectVertex π x
  let C' := (projectLink π equivariant x).connectedComponentEquiv C
  let e := edgeFiberEquiv π equivariant yz
  have first (p : {p : V × A // projectVertex π p = y}) (hx : p.val = x) :
      linkCrossing x (linkDirections C) p.val (e p).val =
        linkCrossing x' (linkDirections C') y z := by
    have adj := edgeFiber_adj π equivariant yz p
    rw [hx] at adj ⊢
    have image := project_crossing_from_apex π equivariant C adj
    have start : x' = y := (congrArg (projectVertex π) hx).symm.trans p.property
    exact image.trans (congrArg₂ (linkCrossing x' (linkDirections C')) start (e p).property)
  have last (p : {p : V × A // projectVertex π p = y}) (hx : (e p).val = x) :
      linkCrossing x (linkDirections C) p.val (e p).val =
        linkCrossing x' (linkDirections C') y z := by
    have adj := (edgeFiber_adj π equivariant yz p).symm
    rw [hx] at adj ⊢
    have image := project_crossing_from_apex π equivariant C adj
    have start : x' = z := (congrArg (projectVertex π) hx).symm.trans (e p).property
    rw [linkCrossing_symm x (linkDirections C) x p.val, linkCrossing_symm x' (linkDirections C') z y]
    exact congrArg Neg.neg (image.trans
      (congrArg₂ (linkCrossing x' (linkDirections C')) start p.property))
  change (∑ᶠ p : {p : V × A // projectVertex π p = y},
    k * linkCrossing x (linkDirections C) p.val (e p).val) =
      k * linkCrossing x' (linkDirections C') y z
  by_cases hy : y = x'
  · let p₀ : {p : V × A // projectVertex π p = y} := ⟨x,hy.symm⟩
    rw [finsum_eq_single _ p₀]
    · rw [first p₀ rfl]
    · intro p different
      have no : (e p).val ≠ x := fun hx => yz.ne
        (hy.trans ((e p).property.symm.trans (congrArg (projectVertex π) hx)).symm)
      rw [linkCrossing_off_vertex _ (fun hx => different (Subtype.ext hx)) no, mul_zero]
  by_cases hz : z = x'
  · let p₀ := e.symm ⟨x,hz.symm⟩
    have p₀_end : (e p₀).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hz.symm⟩)
    rw [finsum_eq_single _ p₀]
    · rw [last p₀ p₀_end]
    · intro p different
      have no : (e p).val ≠ x := fun h => different (e.injective (Subtype.ext (h.trans p₀_end.symm)))
      rw [linkCrossing_off_vertex _ (fun eq => hy (p.property.symm.trans
        (congrArg (projectVertex π) eq))) no, mul_zero]
  have zero (p : {p : V × A // projectVertex π p = y}) :
      k * linkCrossing x (linkDirections C) p.val (e p).val = 0 := by
    rw [linkCrossing_off_vertex _ (fun eq => hy (p.property.symm.trans (congrArg (projectVertex π) eq)))
      (fun eq => hz ((e p).property.symm.trans (congrArg (projectVertex π) eq))), mul_zero]
  rw [linkCrossing_off_vertex _ hy hz, mul_zero, finsum_eq_zero_of_forall_eq_zero zero]

variable [Fintype V] [TopologicalSpace A] [DiscreteTopology A]

include equivariant in
/-- A link component in the target has a finitely supported vertex potential
if it is covered by a simply connected, at-most-one-ended voltage cover. -/
theorem linkCrossing_finitePotential_of_cover
    [SimplyConnectedSpace (v.TotalSpace (A := A))]
    (connected : (v.sheetGraph A).Preconnected) (oneEnd : Subsingleton (v.sheetGraph A).end)
    (onto : Function.Surjective π) {x : V × B} (C : (linkGraph v x).ConnectedComponent) (k : ℤ) :
    ∃ height : V × B → ℤ, height.HasFiniteSupport ∧
      ∀ ⦃y z⦄, (v.sheetGraph B).Adj y z →
        k * linkCrossing x (linkDirections C) y z = height z - height y := by
  obtain ⟨s,hs⟩ := onto x.2
  rcases x with ⟨i,b⟩
  change π s = b at hs
  subst b
  let φ := projectLink (v := v) π equivariant (i,s)
  let D := φ.connectedComponentEquiv.symm C
  have image : φ.connectedComponentEquiv D = C := φ.connectedComponentEquiv.apply_symm_apply C
  obtain ⟨height, finite, agrees⟩ :=
    linkCrossing_finitePotential_of_simplyConnected connected oneEnd D k
  refine ⟨fiberSum (projectVertex π) height, fiberSum_finite _ height finite, fun y z yz => ?_⟩
  rw [fiberSum_two_ends _ height finite (edgeFiberEquiv π equivariant yz)]
  simp_rw [← agrees (edgeFiber_adj π equivariant yz _)]
  have sum := linkCrossing_finsum π equivariant D k yz
  change _ = k * linkCrossing (projectVertex π (i,s)) (linkDirections (φ.connectedComponentEquiv D)) y z at sum
  rw [image] at sum
  exact sum.symm

end WellNestedWordProblem.Geometry.NormalPattern.LiftedCell

#print axioms WellNestedWordProblem.Geometry.NormalPattern.LiftedCell.linkCrossing_finitePotential_of_cover
