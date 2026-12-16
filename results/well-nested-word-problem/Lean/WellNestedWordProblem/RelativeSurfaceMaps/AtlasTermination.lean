import WellNestedWordProblem.RelativeSurfaceMaps.AtlasEdgeSupport
import WellNestedWordProblem.RelativeSurfaceMaps.StableCoreRefinements
import WNClassificationUniqueRoots

namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

theorem free_centralizer {B : Type} [Finite B] (x : FreeGroup B) (hx : x ≠ 1) :
    IsCyclic (Subgroup.centralizer ({x} : Set (FreeGroup B))) := by
  classical
  let G := FreeGroup B
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Group.FG G := Group.fg_def.mpr ⟨Finset.univ.image (@FreeGroup.of B), by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using FreeGroup.closure_range_of B⟩
  let free : IsFreeGroup (⊤ : Subgroup G) := IsFreeGroup.ofMulEquiv (Subgroup.topEquiv (G := G)).symm
  have wp := WellNestedWordProblem.hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup (G := G) ⟨⊤, inferInstance, free⟩
  obtain ⟨T, ev, ⟨mark⟩⟩ := WNPlane.fg_marking G
  have tf (g : G) (hg : IsOfFinOrder g) : g = 1 := by
    obtain ⟨n, hn, eq⟩ := hg.exists_pow_eq_one
    exact (pow_left_inj hn.ne').mp (eq.trans (one_pow n).symm)
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mark
  exact WellNestedWordProblem.Classification.centralizer_cyclic m
    ((WellNestedWordProblem.hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp wp) tf x hx

variable {B : Type} [Fintype B] [DecidableEq B]
variable (V : ℕ → Type) (t : ∀ i, Rooted (V i))
variable (a : ∀ i, Action (FreeGroup B) (V i) (t i)) (A : ∀ i, Atlas (a i))
variable (X : ∀ i, Orbit (a i) → Type) [∀ i o, Fintype (X i o)] [∀ i o, DecidableEq (X i o)]
variable (basis : ∀ i o, Fix (a i) ((A i).domain.point o) ≃* FreeGroup (X i o))
variable (noncyc : ∀ i (o : (A i).Old), ¬IsMulCommutative (Fix (a i) ((A i).domain.point o.val)))
variable (nonisolated : ∀ i (c : (A i).Center), Nonempty (Ports (A i).domain c.val))

include noncyc nonisolated in
/-- A uniformly bounded chain of actual cyclic splittings cannot keep
losing a relatively freely indecomposable noncyclic vertex stabilizer
if the ambient edge directions persist and ellipticity decreases. -/
theorem no_atlas_chain (m : ℕ)
    (bounded : ∀ i, Nat.card (A i).Center ≤ m)
    (clean : ∀ i, (A i).DistinctCenters)
    (preserve : ∀ i, edgeSupport (a i) ⊆ edgeSupport (a (i + 1)))
    (drops : ∀ i H, Elliptic (a (i + 1)) H → Elliptic (a i) H)
    (lost : ∀ i, ∃ (v : V i) (old : (A i).side (orbitOf (a i) v) = true),
      ¬ Elliptic (a (i + 1)) (Fix (a i) v) ∧
        ¬ HasFreeSplitting (fun p =>
          ((basis i (orbitOf (a i) v)) ((A i).rim ⟨_, old⟩ p)).toWord)) : False := by
  classical
  let S (i : ℕ) := (A i).support
  have asSet (i : ℕ) : (S i : Set (Class (FreeGroup B))) = edgeSupport (a i) :=
    (A i).coe_support free_centralizer (nonisolated i)
  have inc (i : ℕ) : S i ⊆ S (i + 1) := by
    intro q h
    have at_ : q ∈ (S i : Set (Class (FreeGroup B))) := h
    have next := preserve i (asSet i ▸ at_)
    change q ∈ (S (i+1) : Set (Class (FreeGroup B)))
    rw [asSet]
    exact next
  obtain ⟨k, stable⟩ := stable_support S m inc (fun i => ((A i).support_card).trans (bounded i))
  let L := {c : Class (FreeGroup B) // c ∈ S k}
  let _ : Fintype L := Finset.fintypeCoeSort _
  have representatives (l : L) : ∃ r : FreeGroup B, r ≠ 1 ∧ ∀ y : FreeGroup B, direction y = l.val →
      ∃ (g : FreeGroup B) (n : ℤ), y = (MulAut.conj g) (r ^ n) := by
    have at_ : l.val ∈ edgeSupport (a k) := asSet k ▸ l.property
    obtain ⟨e, x, hx, fx, dir⟩ := at_
    obtain ⟨r, hr, powers⟩ := generator_and_powers free_centralizer x hx
    exact ⟨r, hr, fun y h => powers y (h.trans dir.symm)⟩
  choose r hr power using representatives
  let ball := Atlas.uniformBall r
  apply no_bounded_chain ball (fun j => V (k+j)) (fun j => t (k+j)) (fun j => a (k+j))
    (fun j => drops (k+j))
  intro j
  let i := k + j
  have supp : (A i).Supported r := by
    intro c
    let name := direction (A i |>.root c : FreeGroup B)
    have mem : name ∈ S i := Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    let l : L := ⟨name, stable j ▸ mem⟩
    obtain ⟨g, n, eq⟩ := power l _ rfl
    exact ⟨l, g, n, eq⟩
  obtain ⟨v, old, gone, irr⟩ := lost i
  obtain ⟨g, F, hF, eq⟩ := (A i).actual_support r (X i) (basis i) (noncyc i)
    hr (clean i) supp v old irr
  exact ⟨v, gone, g, F, hF, eq⟩

#print axioms no_atlas_chain
end WellNestedWordProblem.RelativeSurfaceMaps.Refinement
