import WellNestedWordProblem.CubicalGeometry.PeripheralNeighborhoods

/-! Uniform intersections of ordinary neighborhoods of two cosets
whenever their common stabilizer is finite. The two subgroup
families can be different. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G T I J : Type} [GroupLaw G] {ev : T→G}

private theorem prod_stabilizer {X Y : Type} [MulAction G X] [MulAction G Y] (a : X) (b : Y) :
    MulAction.stabilizer G (a,b)=MulAction.stabilizer G a⊓MulAction.stabilizer G b := by
  ext g
  simp [MulAction.mem_stabilizer_iff,Prod.ext_iff]

theorem mixed_neighborhoods [Fintype I] [Fintype J] (m : Marking ev) (P : I→Subgroup G) (H : J→Subgroup G)
    (R : Nat) : ∃B : Nat,∀(u : Coset P) (v : Coset H), Finite (MulAction.stabilizer G u⊓MulAction.stabilizer G v : Subgroup G) →
      ∀x y,Near m P u x R → Near m H v x R → Near m P u y R → Near m H v y R → (wordDistance m).d x y≤B := by
  classical
  let W := (ballWindow m P R ×ˢ ballWindow m H R).filter (fun z => Finite (MulAction.stabilizer G z))
  let pool := finite_window_transport W (fun z hz => (Finset.mem_filter.mp hz).2)
  refine ⟨pool.toFinset.sup m.norm.len,?_⟩
  intro u v finite x y ax bx ay by_
  let z := (u,v)
  have fixed : Finite (MulAction.stabilizer G z) := (prod_stabilizer (G:=G) u v) ▸ finite
  have inW (a : G) (ap : Near m P u a R) (ah : Near m H v a R) : a⁻¹ • z∈W := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨near_window m P u a R ap,near_window m H v a R ah⟩,?_⟩
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    let φ := (MulAut.conj a⁻¹).toMonoidHom
    exact Finite.of_surjective (φ.subgroupMap _) (φ.subgroupMap_surjective _)
  have mem : x⁻¹*y∈pool.toFinset := pool.mem_toFinset.mpr ⟨y⁻¹ • z,inW y ay by_,by simpa [mul_smul] using inW x ax bx⟩
  exact Finset.le_sup (f:=m.norm.len) mem

theorem stabilizer_rep (P : I→Subgroup G) (i : I) (x : G) :
    MulAction.stabilizer G (representative P i x)=(P i).map (MulAut.conj x).toMonoidHom := by
  ext g
  rw [MulAction.mem_stabilizer_iff,fixes_rep]
  constructor
  · intro h; exact ⟨_,h,by simp [MulAut.conj_apply,mul_assoc]⟩
  · rintro ⟨p,hp,rfl⟩
    simpa [MulAut.conj_apply,mul_assoc] using hp

#print axioms mixed_neighborhoods
end WellNestedWordProblem.CubicalGeometry.Depth
