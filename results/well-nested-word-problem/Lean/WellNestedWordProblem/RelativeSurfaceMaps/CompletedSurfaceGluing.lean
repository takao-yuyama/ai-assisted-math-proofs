import WellNestedWordProblem.RelativeSurfaceMaps.MarkedTreeFlags
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeGeometricTree

/-! If the old vertices of the completed decomposition have powered
surface models, their pieces give an essential uniform quadratic
family for the original labels. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps.Relative WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam
attribute [local instance] WNPlane.projectInstance

variable {G V I E : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (A : Atlas a) (mark : I → G) (fixed : ∀ i, ∃ v, a.act (mark i) v = v)
variable (live : ∀ i, mark i ≠ 1)
variable (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Cyclic x))
variable (tf : ∀ x : G, IsOfFinOrder x → x = 1)

local notation "U" => A.ExtendedVertex mark
local notation "T" => A.extendedTree mark fixed
local notation "B" => A.extendedAction mark fixed

variable (R : Atlas (A.extendedAction mark fixed)) (sideR : R.side = A.extendedSide mark fixed)

noncomputable def peripheralCenter (i : I) : R.Center :=
  ⟨orbitOf B (A.markerVertex mark i),by
    rw [sideR]
    exact A.markerVertex_cyclic mark fixed i⟩

private theorem leaf_center_marked (c : R.Center) (p : A.MarkedLeaf mark)
    (eq : R.domain.point c.val = .inr p) :
    c ∈ Set.range (A.peripheralCenter mark fixed R sideR) := by
  obtain ⟨i,g,sends⟩ := A.leaf_orbit mark p
  refine ⟨i.val,Subtype.ext ?_⟩
  change orbitOf B (A.markerVertex mark i.val) = c.val
  rw [A.markerVertex_leaf mark i]
  have moves : (B).act g (.inr (A.leafOfMark mark i)) = .inr p := congrArg Sum.inr sends
  rw [← orbit_act B g (.inr (A.leafOfMark mark i)),moves,← eq,R.domain.class_point]

private theorem unmarked_valence (leafless : ∀ v, ¬ Pruning.Terminal t v) (c : R.Center)
    (unmarked : c ∉ Set.range (A.peripheralCenter mark fixed R sideR)) :
    Nontrivial {v : U // (T).Adj (R.domain.point c.val) v} := by
  cases h : R.domain.point c.val with
  | inl v =>
    obtain ⟨x,y,ne,left,right⟩ := Pruning.branch v (leafless v)
    refine ⟨⟨.inl x,?_⟩,⟨.inl y,?_⟩,fun eq => ne (Sum.inl.inj (congrArg Subtype.val eq))⟩
    · exact (Leaves.same_adjacency _).mpr left
    · exact (Leaves.same_adjacency _).mpr right
  | inr p => exact (unmarked (A.leaf_center_marked mark fixed R sideR c p h)).elim

include live cyclic tf in
private theorem peripheral_power (j : I) :
    ∃ (n : ℕ) (b : Bool) (h : G), 0 < n ∧
      (R.root (A.peripheralCenter mark fixed R sideR j) : G) ^ n = h * signed b (mark j) * h⁻¹ := by
  let v := A.markerVertex mark j
  let k := coord R.domain v
  let x : Fix B v := ⟨mark j,A.markerVertex_fixed mark fixed live cyclic tf j⟩
  let c := A.peripheralCenter mark fixed R sideR j
  let u := (R.root c : G)
  obtain ⟨m,hm⟩ := R.full c (toHome R.domain v x)
  have read : u ^ m = (MulAut.conj (k⁻¹)) (mark j) := by
    have eq := congrArg (fun z : Fix B (R.domain.point c.val) => (z : G)) hm
    change u ^ m = k⁻¹ * mark j * k at eq
    simpa only [MulAut.conj_apply,inv_inv] using eq
  have nz : m ≠ 0 := by
    intro zero
    rw [zero,zpow_zero] at read
    exact live j ((MulAut.conj (k⁻¹)).injective (read.symm.trans (map_one _).symm))
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at read
    have pos : 0 < n := Nat.pos_of_ne_zero (fun zero => nz (by simp [zero]))
    exact ⟨n,true,k⁻¹,pos,by simpa only [signed,ite_true,MulAut.conj_apply] using read⟩
  | negSucc n =>
    rw [zpow_negSucc] at read
    have eq := congrArg (fun x : G => x⁻¹) read
    refine ⟨n+1,false,k⁻¹,Nat.succ_pos _,?_⟩
    simpa only [inv_inv,MulAut.conj_apply,mul_inv_rev,mul_assoc,signed,Bool.false_eq_true,ite_false] using eq

include live cyclic tf sideR in
/-- The geometric branch yields the uniform essential family on the
original peripheral family. -/
theorem completed_geometric_family [Fintype I] [Fintype E] [DecidableEq E]
    (basis : G ≃* FreeGroup E) (leafless : ∀ v, ¬ Pruning.Terminal t v)
    (surface : ∀ o : R.Old, PoweredSurfaceModel (R.rim o)) :
    Nonempty (QuadraticFamily mark) := by
  classical
  obtain ⟨x,y,ne,_,_⟩ := Pruning.branch t.root (leafless t.root)
  let _ : Nontrivial U := ⟨.inl x,.inl y,fun eq => ne (Sum.inl.inj eq)⟩
  let named := A.peripheralCenter mark fixed R sideR
  let marked : R.Center → Prop := fun c => c ∈ Set.range named
  let p (i : I) : Mark marked := ⟨named i,⟨i,rfl⟩⟩
  have onto : Function.Surjective p := by
    rintro ⟨c,⟨i,eq⟩⟩
    exact ⟨i,Subtype.ext eq⟩
  choose n sg turn pos reads using A.peripheral_power mark fixed live cyclic tf R sideR
  exact R.surface_tree basis marked (A.unmarked_valence mark fixed R sideR leafless) surface p n onto pos
    mark sg turn reads

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.completed_geometric_family
