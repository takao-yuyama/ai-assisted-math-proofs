import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps

/-! Read an injective peripheral map of actions as a map of marked
group pairs. Full stabilizers give degree one at every lifted orbit. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open Function WellNestedWordProblem.SurfaceGraph.Polygon

noncomputable section

variable {H I J P Q : Type} [Group H] [MulAction H P]
variable {K : Subgroup H} [MulAction K Q]

/-- Equivariant, injective peripheral lifts with unchanged stabilizers
give degree-one maps on the cyclic generators. The peripheral
representatives in the source may lie over the same target orbit. -/
theorem exists_hom_of_peripheral_orbits
    (target : I → H) (base : I → P) (source : J → Q) (point : Q → P)
    (map_move : ∀ (x : K) p, point (x • p) = (x : H) • point p)
    (injective : Injective point)
    (distinct : ∀ i j (x : K), x • source i = source j → i = j)
    (target_stabilizer : ∀ i, MulAction.stabilizer H (base i) = Subgroup.zpowers (target i))
    (stabilizer : ∀ j, (MulAction.stabilizer K (source j)).map K.subtype =
      MulAction.stabilizer H (point (source j)))
    (above : ∀ j, ∃ (i : I) (g : H), point (source j) = g • base i) :
    ∃ (rim : J → K) (f : Hom target rim),
      f.hom = K.subtype ∧ (∀ j, f.degree j = 1) ∧
      ∀ j, point (source j) = f.turn j • base (f.port j) := by
  classical
  choose port turn at_ using above
  let r (j : J) := turn j * target (port j) * (turn j)⁻¹
  have belongs (j : J) : r j ∈ K := by
    have cap : target (port j) ∈ MulAction.stabilizer H (base (port j)) := by
      rw [target_stabilizer]
      exact Subgroup.mem_zpowers_iff.mpr ⟨1, zpow_one _⟩
    have fixes : r j ∈ MulAction.stabilizer H (point (source j)) := by
      change r j • point (source j) = point (source j)
      rw [at_]
      calc
        r j • (turn j • base (port j)) = (r j * turn j) • base (port j) := (mul_smul ..).symm
        _ = turn j • (target (port j) • base (port j)) := by
          rw [show r j * turn j = turn j * target (port j) by dsimp only [r]; group, mul_smul]
        _ = turn j • base (port j) := congrArg (turn j • ·) (show _ from cap)
    rw [← stabilizer] at fixes
    obtain ⟨x, _, same⟩ := fixes
    exact same ▸ x.property
  let rim (j : J) : K := ⟨r j, belongs j⟩
  let f : Hom target rim := {
    hom := K.subtype
    faithful := Subtype.val_injective
    port := port
    degree _ := 1
    positive _ := by decide
    sign _ := true
    turn := turn
    reads j := by simp [signed, rim, r]
    essential := by
      intro i j x same hit
      let u := (turn j)⁻¹ * (x : H) * turn i
      change u ∈ Subgroup.zpowers (target (port j)) at hit
      have fixed : u • base (port j) = base (port j) := by
        change u ∈ MulAction.stabilizer H (base (port j))
        rwa [target_stabilizer]
      have across : point (x • source i) = point (source j) := by
        rw [map_move, at_ i, at_ j, same, ← mul_smul, show (x : H) * turn i = turn j * u by
          dsimp only [u]; group, mul_smul, fixed]
      have eq := distinct i j x (injective across)
      subst i
      refine ⟨rfl, ?_⟩
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hit
      refine Subgroup.mem_zpowers_iff.mpr ⟨n, Subtype.ext ?_⟩
      change (r j) ^ n = (x : H)
      change (target (port j)) ^ n = (turn j)⁻¹ * (x : H) * turn j at hn
      change ((MulAut.conj (turn j)) (target (port j))) ^ n = (x : H)
      rw [← map_zpow, hn, MulAut.conj_apply]
      group }
  exact ⟨rim, f, rfl, fun _ => rfl, at_⟩

end

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.exists_hom_of_peripheral_orbits
