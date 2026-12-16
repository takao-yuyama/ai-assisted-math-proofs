import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic

/-! Finite-index peripheral subgroups that retain a given finite
intersection while avoiding all unwanted elements of a prescribed ball. -/
namespace WellNestedWordProblem.Geometry.PeripheralSeparation
variable {G : Type} [Group G]

private theorem cyclic_residually_finite [IsCyclic G] : Group.ResiduallyFinite G := by
  classical
  cases finite_or_infinite G with
  | inl h => exact inferInstance
  | inr h =>
    apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
    intro x hx
    let e := intCyclicMulEquiv (G:=G)
    let z : Int := (e.symm x).toAdd
    have nz : z≠0 := by
      intro hz
      apply hx
      apply e.symm.injective
      rw [map_one]
      exact congrArg Multiplicative.ofAdd hz
    let n := z.natAbs+1
    have : NeZero n := ⟨by dsimp [n]; omega⟩
    let f : G →* Multiplicative (ZMod n) :=
      (Int.castAddHom (ZMod n)).toMultiplicative.comp e.symm.toMonoidHom
    refine ⟨Multiplicative (ZMod n),inferInstance,inferInstance,f,?_⟩
    intro h
    change (z:ZMod n)=0 at h
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp h
    have d' := Int.natAbs_dvd_natAbs.mpr d
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d'
    change n≤z.natAbs at le
    dsimp [n] at le
    omega

/-- Residual finiteness passes from a finite-index subgroup to its ambient group.
The intermediate subgroup need not be normal. -/
theorem finite_extension (H : Subgroup G) [H.FiniteIndex] [Group.ResiduallyFinite H] :
    Group.ResiduallyFinite G := by
  classical
  apply Group.residuallyFinite_iff_exists_finiteIndex.mpr
  intro x hx
  by_cases h : x∈H
  · have ne : (⟨x,h⟩:H)≠1 := fun eq => hx (congrArg Subtype.val eq)
    obtain ⟨K,hK,away⟩ := Group.residuallyFinite_iff_exists_finiteIndex.mp
      (inferInstance : Group.ResiduallyFinite H) _ ne
    refine ⟨K.map H.subtype,⟨by rw [Subgroup.index_map_subtype]; exact Nat.mul_ne_zero hK.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=H))⟩,?_⟩
    rintro ⟨y,hy,eq⟩
    exact away ((Subtype.ext eq : y=⟨x,h⟩) ▸ hy)
  · exact ⟨H,inferInstance,h⟩

theorem virtually_cyclic_residually_finite (C : Subgroup G) [C.FiniteIndex] [IsCyclic C] :
    Group.ResiduallyFinite G := by
  let _ : Group.ResiduallyFinite C := cyclic_residually_finite
  exact finite_extension C

private theorem common_quotient [Group.ResiduallyFinite G] (xs : List G) (non : ∀x∈xs,x≠1) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀x∈xs, x∉N := by
  induction xs with
  | nil => exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤,by simp⟩
  | cons x xs ih =>
    obtain ⟨N,away⟩ := ih (fun y hy => non y (by simp [hy]))
    obtain ⟨M,other⟩ := Group.exists_finiteIndexNormalSubgroup_notMem x (non x (by simp))
    refine ⟨N⊓M,?_⟩
    intro y hy mem
    rcases List.mem_cons.mp hy with rfl|rest
    · exact other mem.2
    · exact away y rest mem.1

/-- Finite subgroups of virtually cyclic groups survive separation of any
finite set simultaneously. This is the subgroup required before the
quasiconvex combination theorem in Sect. 9. -/
theorem avoid_keeping (C D : Subgroup G) [C.FiniteIndex] [IsCyclic C] [Finite D]
    (bad : List G) (outside : ∀x∈bad,x∉D) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ D≤H ∧ ∀x∈bad,x∉H := by
  classical
  let _ := virtually_cyclic_residually_finite C
  let _ := Fintype.ofFinite D
  let ds : List D := Finset.univ.toList
  let delta := bad.flatMap (fun x => ds.map (fun d => d.1⁻¹*x))
  have non (v) (h:v∈delta) : v≠1 := by
    obtain ⟨x,hx,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h'
    intro eq
    exact outside x hx (eq_of_inv_mul_eq_one eq ▸ d.property)
  obtain ⟨N,exclude⟩ := common_quotient delta non
  let π := QuotientGroup.mk' N.toSubgroup
  let H := (D.map π).comap π
  refine ⟨H,inferInstance,fun d hd => ⟨d,hd,rfl⟩,?_⟩
  intro x hx h
  obtain ⟨d,hd,eq⟩ := h
  have diff : d⁻¹*x∈delta := List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨⟨d,hd⟩,by simp [ds],rfl⟩⟩
  exact exclude _ diff (QuotientGroup.eq.mp eq)

#print axioms avoid_keeping
end WellNestedWordProblem.Geometry.PeripheralSeparation
