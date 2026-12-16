import WellNestedWordProblem.AnnulusSplitting.GeometricAlternationDescent

/-! The half-open geometric strip represents the cyclic cover pointwise. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPeriodStripProjection {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

local notation "Cover" => CosetCover v (1 : G)

/-- The half-open strip contains exactly one representative of every
point of the cyclic cover. -/
theorem project_geometricDeckOrbit_strip_bijective (b : G) (O : Set Cover)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit b O n ↔ n ≤ last) :
    Function.Bijective
      (fun x : {x : Cover | x ∈ geometricDeckOrbit b O 0 \ geometricDeckOrbit b O 1} =>
        v.mapTotalSheet (identityCosetToCoset b) x.val) := by
  let strip := geometricDeckOrbit b O 0 \ geometricDeckOrbit b O 1
  let π := v.mapTotalSheet (identityCosetToCoset b)
  have atZero (x : Cover) : regularDeckHomeomorph v (b ^ (0 : ℤ)) x = x := by
    obtain ⟨z, sheet⟩ := x
    rw [zpow_zero]
    induction sheet using Quotient.inductionOn with
    | _ g =>
      change (⟨z, Geometry.Schreier.vertex 1 (1 * g)⟩ : Cover) = ⟨z, Geometry.Schreier.vertex 1 g⟩
      rw [one_mul]
  constructor
  · intro x y equal
    obtain ⟨k, move⟩ := (mapTotalSheet_identityCosetToCoset_equal_iff b x.val y.val).mp equal
    obtain ⟨n, _, unique⟩ := existsUnique_deck_power_in_geometricDeckOrbit_strip b O x.val (threshold x.val)
    have isZero : regularDeckHomeomorph v (b ^ (0 : ℤ)) x.val ∈ strip := by
      rw [atZero]
      exact x.property
    have isK : regularDeckHomeomorph v (b ^ k) x.val ∈ strip := by
      rw [move]
      exact y.property
    have kZero : k = 0 := (unique k isK).trans (unique 0 isZero).symm
    subst k
    exact Subtype.ext ((atZero x.val).symm.trans move)
  · intro y
    obtain ⟨x, eq⟩ := (mapTotalSheet_identityCosetToCoset_properties (v := v) b).2.2 y
    obtain ⟨k, inside, _⟩ := existsUnique_deck_power_in_geometricDeckOrbit_strip b O x (threshold x)
    let z := regularDeckHomeomorph v (b ^ k) x
    refine ⟨⟨z, inside⟩, ?_⟩
    exact ((mapTotalSheet_identityCosetToCoset_equal_iff b x z).mpr ⟨k, rfl⟩).symm.trans eq

/-- The half-open strip of a positioned axis projects bijectively. -/
theorem LocallyShortestAxis.project_geometric_period_strip_bijective {a : G}
    (A : LocallyShortestAxis v a) (b : G) (i : Bool)
    (threshold : ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit b i n ↔ n ≤ last) :
    Function.Bijective
      (fun x : {x : Cover | x ∈ A.geometricSideOrbit b i 0 \ A.geometricSideOrbit b i 1} =>
        v.mapTotalSheet (identityCosetToCoset b) x.val) :=
  project_geometricDeckOrbit_strip_bijective b (A.side i) threshold

end WellNestedWordProblem.AnnulusSplitting.Tracks
