import WellNestedWordProblem.RelativeSurfaceMaps.AtlasTermination
import WellNestedWordProblem.RelativeSurfaceMaps.MaximalMarkers

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.RelativeSurfaceMaps.AxisCore WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
open WellNestedWordProblem.SurfaceGraph.Polygon

variable {B : Type} [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
private theorem subgroup_centralizer (H : Subgroup (FreeGroup B)) (x : H) (live : x ≠ 1) :
    IsCyclic (Subgroup.centralizer ({x} : Set H)) := by
  let C := Subgroup.centralizer ({(x : FreeGroup B)} : Set (FreeGroup B))
  let K := Subgroup.centralizer ({x} : Set H)
  have non : (x : FreeGroup B) ≠ 1 := fun h => live (Subtype.ext h)
  let _ : IsCyclic C := Refinement.free_centralizer x.val non
  let h := (H.subtype.comp K.subtype).codRestrict C fun u =>
    Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.property))
  apply isCyclic_of_injective h
  intro y z same
  exact Subtype.ext (Subtype.ext (congrArg (fun x : C => (x : FreeGroup B)) same))

/-- The finite-core bound applies to an arbitrary marked peripheral
family in a free vertex group, including extra marks from the ambient
splitting. Only the ambient directions enter the uniform threshold. -/
theorem bounded_generators_with_markers {I L Y : Type} [Fintype I] [Fintype L]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (H : Subgroup (FreeGroup B)) (basis : H ≃* FreeGroup Y)
    (nonabelian : ¬ IsMulCommutative H) (u : I → H) (uLive : ∀ i, u i ≠ 1)
    (r : L → FreeGroup B) (rLive : ∀ l, r l ≠ 1)
    (power : ∀ (l : L) (y : FreeGroup B), direction y = direction (r l) →
      ∃ (g : FreeGroup B) (n : ℤ), y = (MulAut.conj g) ((r l)^n))
    (support : ∀ i, ∃ l, direction (u i : FreeGroup B) = direction (r l))
    (irreducible : ¬ HasFreeSplitting (fun i => (basis (u i)).toWord)) :
    ∃ (g : FreeGroup B) (S : Finset (FreeGroup B)),
      (∀ x ∈ S, FreeGroup.norm x + 1 ≤
        4 * Nat.card Y * Nat.card {x : FreeGroup B // FreeGroup.norm x ≤ Atlas.supportPeriod r}) ∧
      (Subgroup.closure (S : Set (FreeGroup B))).map (MulAut.conj g).toMonoidHom = H := by
  classical
  obtain ⟨J,finite,s,sLive,maximal,distinct,covered,origin⟩ :=
    maximal_markers (subgroup_centralizer H) u uLive
  let _ := finite
  have support' (j : J) : ∃ (l : L) (g : FreeGroup B) (n : ℤ), n ≠ 0 ∧
      (s j : FreeGroup B) = (MulAut.conj g) ((r l)^n) := by
    obtain ⟨i,n,_,eq⟩ := origin j
    obtain ⟨l,label⟩ := support i
    have vLive : (s j : FreeGroup B) ≠ 1 := fun h => sLive j (Subtype.ext h)
    have wLive : (u i : FreeGroup B) ≠ 1 := fun h => uLive i (Subtype.ext h)
    have comm : Commute (s j : FreeGroup B) (u i : FreeGroup B) := by
      rw [congrArg (fun z : H => (z : FreeGroup B)) eq]
      exact (Commute.refl _).zpow_right n
    have dir := same_direction Refinement.free_centralizer vLive wLive comm
    obtain ⟨g,k,hk⟩ := power l _ (dir.trans label)
    refine ⟨l,g,k,?_,hk⟩
    intro zero
    exact vLive (by simpa only [zero,zpow_zero,map_one] using hk)
  choose key g n nz eq using support'
  let bit (j : J) := decide (0 ≤ n j)
  let z (j : J) := signed (bit j) (r (key j))
  let R : Roots H (L × Bool) J := {
    word := Atlas.wordAt r
    positive := fun p => positive_word _ (by cases p.2 <;> simp [signed,rLive p.1])
    reduced := fun p => cyclically_reduced _
    root := fun j => (key j,bit j)
    base := fun j => g j * conjugator (z j)
    degree := fun j => (n j).natAbs
    positiveDegree := fun j => Int.natAbs_pos.mpr (nz j)
    shift := s
    reads := fun j => by
      let x := FreeGroup.mk (cyclicWord (z j))
      have normalize : z j = (MulAut.conj (conjugator (z j))) x := normalized _
      have once : (z j)^(n j).natAbs =
          (MulAut.conj (conjugator (z j))) (x^(n j).natAbs) :=
        (congrArg (fun w => w^(n j).natAbs) normalize).trans (map_pow _ _ _).symm
      rw [eq j,Atlas.oriented_power]
      change (MulAut.conj (g j)) ((z j)^(n j).natAbs) =
        (g j * conjugator (z j)) * x^(n j).natAbs * (g j * conjugator (z j))⁻¹
      rw [once]
      simp only [MulAut.conj_apply]
      group
    separate := separated_generators (subgroup_centralizer H) s sLive maximal distinct }
  have fg : Group.FG H := Group.fg_of_surjective (f := basis.symm.toMonoidHom) basis.symm.surjective
  have live : H ≠ ⊥ := by
    intro eq
    apply nonabelian
    rw [eq]
    infer_instance
  have irr : ¬ HasFreeSplitting (fun j => (basis (R.shift j)).toWord) := by
    intro split
    exact irreducible ((split_iff_maximal_markers basis nonabelian u s sLive covered origin).mpr split)
  exact bounded_generators R ((Group.fg_iff_subgroup_fg H).mp fg) live basis irr

#print axioms bounded_generators_with_markers
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
