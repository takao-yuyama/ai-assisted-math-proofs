import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleCosetWallCollision

/-! Translate an incident convex carrier to a fixed wall. The
set of translations is a finite union of double cosets when
there are finitely many wall orbits in the carrier. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
variable {G W Y : Type} [Group G] [MulAction G W] [MulAction G Y]

def wallTranslations (incident : W → Y → Prop) (w : W) (y : Y) : Set G :=
  {g | incident w (g•y)}

/-- The possible translations are indexed by the wall orbits of
the carrier that occur in the orbit of the prescribed wall. -/
theorem wall_translations_are_double_cosets (incident : W → Y → Prop)
    (equiv : ∀ g : G, ∀ w y, incident (g•w) (g•y) ↔ incident w y)
    (w : W) (y : Y) {J : Type} (rep : J → W) (move : J → G)
    (hit : ∀ j, incident (rep j) y) (match_ : ∀ j, move j•rep j=w)
    (orbitCover : ∀ z : W, incident z y → (∃ g : G, g•z=w) →
      ∃ j : J, ∃ b ∈ MulAction.stabilizer G y, b•z=rep j) :
    wallTranslations incident w y = ⋃ j, doubleCosetSet (MulAction.stabilizer G w) (MulAction.stabilizer G y) (move j) := by
  ext g
  constructor
  · intro hg
    change incident w (g•y) at hg
    let z := g⁻¹•w
    have loc : incident z y := (equiv g z y).mp (by
      have same : g•z=w := smul_inv_smul _ _
      rwa [same])
    obtain ⟨j,b,hb,choose⟩ := orbitCover z loc ⟨g,smul_inv_smul _ _⟩
    have fix : (move j*b*g⁻¹)•w=w := by
      rw [mul_smul,mul_smul,←show z=g⁻¹•w from rfl,choose,match_]
    have back : (move j*b*g⁻¹)⁻¹∈MulAction.stabilizer G w :=
      (MulAction.stabilizer G w).inv_mem (MulAction.mem_stabilizer_iff.mpr fix)
    exact Set.mem_iUnion.mpr ⟨j,mem_doubleCosetSet.mpr ⟨_,back,b,hb,by group⟩⟩
  · intro hg
    obtain ⟨j,inside⟩ := Set.mem_iUnion.mp hg
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_doubleCosetSet.mp inside
    have atWall : incident w (move j•y) := by
      rw [←match_ j]
      exact (equiv (move j) (rep j) y).mpr (hit j)
    change incident w ((a*move j*b)•y)
    rw [mul_smul,MulAction.mem_stabilizer_iff.mp hb,mul_smul]
    have moved := (equiv a w (move j•y)).mpr atWall
    rwa [MulAction.mem_stabilizer_iff.mp ha] at moved

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.wall_translations_are_double_cosets
