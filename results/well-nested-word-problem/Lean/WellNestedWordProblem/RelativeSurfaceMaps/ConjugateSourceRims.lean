import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps

/-! A change of basepoint on each source boundary leaves an essential
map of pairs essential, with its degrees and target labels intact. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.SurfaceGraph

variable {H K I J : Type} [Group H] [Group K] {target : I → H} {rim : J → K}

/-- Conjugate each source boundary by its own basepoint path. -/
def Hom.conjugateSourceRims (f : Hom target rim) (base : J → K) :
    Hom target (fun j => base j * rim j * (base j)⁻¹) where
  hom := f.hom
  faithful := f.faithful
  port := f.port
  degree := f.degree
  positive := f.positive
  sign := f.sign
  turn j := f.hom (base j) * f.turn j
  reads j := by
    rw [map_mul,map_mul,map_inv,f.reads,mul_inv_rev]
    simp only [mul_assoc]
  essential i j x same hit := by
    let y := (base j)⁻¹ * x * base i
    have change_base :
        (f.turn j)⁻¹ * f.hom y * f.turn i =
          (f.hom (base j) * f.turn j)⁻¹ * f.hom x * (f.hom (base i) * f.turn i) := by
      simp only [y,map_mul,map_inv,mul_inv_rev,mul_assoc]
    rw [←change_base] at hit
    obtain ⟨rfl,inside⟩ := f.essential i j y same hit
    obtain ⟨n,reads⟩ := Subgroup.mem_zpowers_iff.mp inside
    refine ⟨rfl,Subgroup.mem_zpowers_iff.mpr ⟨n,?_⟩⟩
    let c : K ≃* K := MulAut.conj (base i)
    change c (rim i) ^ n = x
    rw [←map_zpow,reads]
    change base i * ((base i)⁻¹ * x * base i) * (base i)⁻¹ = x
    group

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Hom.conjugateSourceRims
