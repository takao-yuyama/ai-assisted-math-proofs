import WellNestedWordProblem.MalnormalSpecialQuotients.SafeCarrierModels
import WellNestedWordProblem.MalnormalSpecialQuotients.WallNarrownessFromFirstExit

/-! Synchronism with a wall bank controls other elevations of
the same coarse boundary. At the first exit from the boundary
neighbourhood, a nearby wall is in the required fine wall orbit. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {G W : Type} [Group G] [MulAction G W]
variable {D : Distance W}

theorem same_coarse_translate_in_auxiliary_image
    (A B T : Set W) (K N : Subgroup G) (below : K≤N)
    (includeA : A⊆T) (stable : ∀ g∈carrierJoin A B N, ∀ x∈T, g • x∈T)
    (sync : ∀ g∈N, (B∩g • A).Nonempty →
      g∈(MulAction.stabilizer G B⊓N : Set G)*(MulAction.stabilizer G A⊓N : Set G))
    (g : G) (inN : g∈N) (k : K) (common : (k.val • B∩g • A).Nonempty) :
    letI := MulAction.compHom W K.subtype
    let z := vertex (V := W) K
    z '' (g • A)⊆z '' T := by
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  change z '' (g • A)⊆z '' T
  obtain ⟨x,hxB,hxA⟩ := common
  obtain ⟨b,hb,readB⟩ := hxB
  obtain ⟨a,ha,readA⟩ := hxA
  have intersect : (B∩(k.val⁻¹*g) • A).Nonempty := by
    refine ⟨b,hb,a,ha,?_⟩
    change (k.val⁻¹*g) • a=b
    change g • a=x at readA
    change k.val • b=x at readB
    rw [mul_smul,readA,←readB,inv_smul_smul]
  have exact_ := sync (k.val⁻¹*g) (N.mul_mem (N.inv_mem (below k.property)) inN) intersect
  obtain ⟨q,hq,p,hp,factor⟩ := Set.mem_mul.mp exact_
  have join : k.val⁻¹*g∈carrierJoin A B N := by
    rw [←factor]
    exact (carrierJoin A B N).mul_mem ((show MulAction.stabilizer G B⊓N≤carrierJoin A B N from le_sup_right) hq)
      ((show MulAction.stabilizer G A⊓N≤carrierJoin A B N from le_sup_left) hp)
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  refine ⟨(k.val⁻¹*g) • y,stable _ join _ (includeA hy),?_⟩
  change z ((k.val⁻¹*g) • y)=z (g • y)
  rw [mul_smul]
  exact vertex_smul k⁻¹ _

theorem first_exit_has_near_wall_translate
    (A B T : Set W) (K N : Subgroup G) (below : K≤N)
    (R : ℕ) (safe : ∀ g∈N, ∀ x∈A, ∀ y∈A, D.d x (g • y)≤2*R+1 → g • A=A)
    (close : ∀ x∈T, ∃ g∈N, ∃ y∈A∪B, D.d x (g • y)≤R)
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y) {x : W}
    (outside : x∉Superconvex.neighborhood D A R) (inside : x∈Superconvex.neighborhood D A (R+1))
    (inModel : ∃ k : K, x∈k.val • T) :
    ∃ g∈N, ∃ y∈B, D.d x (g • y)≤R ∧ g • y∈Superconvex.neighborhood D A (2*R+1) := by
  obtain ⟨p,hp,nearP⟩ := inside
  obtain ⟨k,y,hy,move⟩ := inModel
  obtain ⟨g,hg,z,hz,dist⟩ := close y hy
  let u := k.val*g
  have nu : u∈N := N.mul_mem (below k.property) hg
  have near : D.d x (u • z)≤R := by
    rw [show u • z=k.val • (g • z) from mul_smul ..,←move,iso]
    exact dist
  have closeB : D.d (u • z) p≤2*R+1 := by
    have tri := D.triangle (u • z) x p
    rw [D.symm (u • z) x] at tri
    omega
  rcases hz with hz|hz
  · exfalso
    have fixed := safe u nu p hp z hz ((D.symm _ _).le.trans closeB)
    have member : u • z∈A := fixed ▸ Set.smul_mem_smul_set hz
    exact outside ⟨u • z,member,near⟩
  · exact ⟨u,nu,z,hz,near,p,hp,closeB⟩

theorem nearby_wall_translate_has_based_wall_orbit
    (A B : Set W) (K N : Subgroup G) (R : ℕ)
    (keep : MulAction.stabilizer G A⊓N≤K)
    (sync : ∀ g∈N, (Superconvex.neighborhood D A R∩g • B).Nonempty →
      g∈(MulAction.stabilizer G A⊓N : Set G)*(MulAction.stabilizer G B⊓N : Set G))
    {g : G} (member : g∈N) (near : (Superconvex.neighborhood D A R∩g • B).Nonempty) :
    ∃ k : K, k.val • B=g • B := by
  obtain ⟨p,hp,q,hq,factor⟩ := Set.mem_mul.mp (sync g member near)
  let k : K := ⟨p,keep hp⟩
  have fixed : q • B=B := hq.1
  refine ⟨k,?_⟩
  change p • B=g • B
  rw [←factor,mul_smul,fixed]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam.same_coarse_translate_in_auxiliary_image
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam.first_exit_has_near_wall_translate
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam.nearby_wall_translate_has_based_wall_orbit
