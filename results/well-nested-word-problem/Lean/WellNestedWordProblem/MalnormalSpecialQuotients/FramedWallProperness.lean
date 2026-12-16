import WellNestedWordProblem.MalnormalSpecialQuotients.MarkingWithFiniteFrames
import WellNestedWordProblem.CubicalGeometry.ProperCocompactWallData

/-! A bounded perturbation of the distinguished slice preserves
proper separation after adding finite frames. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Q W I : Type} [GroupLaw G] [Group Q] [Finite Q] [MulAction G W]

local instance instMulAction_wNMSQTFramedWallProperness : MulAction G G where
  smul := (· * ·)
  one_smul := one_mul
  mul_smul := mul_assoc

variable (side : W → G → Bool) (anchor : I → G) (tag : I → Option W) (slot : Q → I)

theorem framed_physical_separation_proper
    (equivariant : ∀ (g : G) w x,side (g • w) (g*x)=side w x)
    (oldFinite : ∀ x y : G,(physicalSeparators side x y).Finite)
    (oldProper : ∀ R, {g : G | (physicalSeparators side 1 g).ncard≤R}.Finite)
    (anchorOne : anchor (slot 1)=1) (plain : tag (slot 1)=none) :
    ∀ R, {x : G×Q | (physicalSeparators (framedWallSide side anchor tag slot) 1 x).ncard≤R}.Finite := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let read : (W×Q) → (G×Q) → Bool := framedWallSide (G:=G) side anchor tag slot
  let B := Finset.univ.sup (fun q : Q=>(physicalSeparators side 1 (anchor (slot q))).ncard)+1
  have atOne (w : W) : read (w,1) 1=side w 1 := by
    change wallOnMarkedSite side anchor tag w (1,slot ((1 : Q)⁻¹*1))=side w 1
    rw [inv_one,mul_one,wall_on_plain_site side anchor tag 1 (slot 1) w plain]
    change side w (1*anchor (slot 1))=side w 1
    rw [anchorOne,one_mul]
  have bound (x : G×Q) :
      (physicalSeparators side 1 x.1).ncard≤(physicalSeparators read 1 x).ncard+B := by
    let C := physicalSeparators read 1 x
    let T := {w : W | tag (slot x.2)=some (x.1⁻¹ • w)}
    let N := physicalSeparators side x.1 (x.1*anchor (slot x.2))
    let map : W → W×Q := fun w=>(w,1)
    have inj : Function.Injective map := fun _ _ eq=>congrArg Prod.fst eq
    have small : T.Finite ∧ T.ncard≤1 := by
      cases ht : tag (slot x.2) with
      | none =>
        have empty : T=∅ := by ext w; simp [T,ht]
        rw [empty]
        exact ⟨Set.finite_empty,by simp⟩
      | some s =>
        have pair : T⊆{x.1 • s} := by
          intro w hw
          change tag (slot x.2)=some (x.1⁻¹ • w) at hw
          have eq : s=x.1⁻¹ • w := Option.some.inj (ht.symm.trans hw)
          exact Set.mem_singleton_iff.mpr (by
            simpa only [smul_inv_smul] using (congrArg (x.1 • ·) eq).symm)
        exact ⟨Set.finite_singleton _ |>.subset pair,(Set.ncard_le_ncard pair (Set.finite_singleton _)).trans (by simp)⟩
    have shift : (MulAction.toPerm x.1) '' physicalSeparators side 1 (anchor (slot x.2))=N := by
      ext w
      constructor
      · rintro ⟨v,hv,rfl⟩
        change side v 1≠side v (anchor (slot x.2)) at hv
        change side (x.1 • v) x.1≠side (x.1 • v) (x.1*anchor (slot x.2))
        simpa only [mul_one,equivariant] using (show
          side (x.1 • v) (x.1*1)≠side (x.1 • v) (x.1*anchor (slot x.2)) from by rwa [equivariant,equivariant])
      · intro hw
        refine ⟨x.1⁻¹ • w,?_,smul_inv_smul x.1 w⟩
        change side (x.1⁻¹ • w) 1≠side (x.1⁻¹ • w) (anchor (slot x.2))
        rw [←equivariant x.1 (x.1⁻¹ • w) 1,←equivariant x.1 (x.1⁻¹ • w) (anchor (slot x.2)),
          smul_inv_smul,mul_one]
        exact hw
    have sep :
        physicalSeparators side 1 x.1⊆(map ⁻¹' C∪N)∪T := by
      intro w apart
      by_cases tagHere : w∈T
      · exact .inr tagHere
      by_cases near : w∈N
      · exact .inl (.inr near)
      refine .inl (.inl ?_)
      change read (w,1) 1≠read (w,1) x
      have no : tag (slot x.2)≠some (x.1⁻¹ • w) := tagHere
      have exactRead : read (w,1) x=side w (x.1*anchor (slot x.2)) := by
        simp only [read,framedWallSide,inv_one,one_mul,wallOnMarkedSite,ite_eq_right no]
        rfl
      rw [atOne,exactRead]
      exact apart.trans_eq (not_not.mp near)
    have hC : C.Finite := framed_wall_separators_finite side anchor tag slot oldFinite _ _
    have hN : N.Finite := oldFinite _ _
    have fins : ((map ⁻¹' C∪N)∪T).Finite := ((hC.preimage inj.injOn).union hN).union small.1
    have main := Set.ncard_le_ncard sep fins
    have count₁ := Set.ncard_union_le (map ⁻¹' C∪N) T
    have count₂ := Set.ncard_union_le (map ⁻¹' C) N
    have pre := Set.ncard_le_ncard (show map '' (map ⁻¹' C)⊆C from Set.image_preimage_subset _ _) hC
    rw [Set.ncard_image_of_injective _ inj] at pre
    have extra : N.ncard+1≤B := by
      rw [←shift,Set.ncard_image_of_injective _ (MulAction.toPerm x.1).injective]
      exact Nat.add_le_add_right (Finset.le_sup (f:=fun q : Q=>(physicalSeparators side 1 (anchor (slot q))).ncard)
        (Finset.mem_univ x.2)) 1
    have one := small.2
    change (physicalSeparators side 1 x.1).ncard ≤ C.ncard+B
    omega
  intro R
  apply ((oldProper (R+B)).prod (Set.finite_univ : (Set.univ : Set Q).Finite)).subset
  intro x hx
  exact ⟨(bound x).trans (Nat.add_le_add_right hx B),Set.mem_univ _⟩

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.framed_physical_separation_proper
