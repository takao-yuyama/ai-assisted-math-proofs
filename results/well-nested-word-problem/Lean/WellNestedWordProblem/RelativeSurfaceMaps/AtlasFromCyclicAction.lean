import WellNestedWordProblem.RelativeSurfaceMaps.RelativeCylinders
import WNBassCyclicResidueSystem

/-! Recover the peripheral coordinates of a finite bipartite cyclic
decomposition directly from its tree action. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} (a : Action G V t)

private theorem int_generator_spans {H : Type} [Group H] (e : Multiplicative ℤ ≃* H) (x : H) :
    ∃ n : ℤ, e (Multiplicative.ofAdd 1) ^ n = x := by
  refine ⟨(e.symm x).toAdd,?_⟩
  rw [← map_zpow]
  have eq : Multiplicative.ofAdd (1 : ℤ) ^ (e.symm x).toAdd = e.symm x := by
    change Multiplicative.ofAdd ((e.symm x).toAdd • (1 : ℤ)) = e.symm x
    simp only [zsmul_eq_mul,mul_one,Int.cast_id]
    rfl
  exact (congrArg e eq).trans (e.apply_symm_apply x)

private theorem int_generator_live {H : Type} [Group H] (e : Multiplicative ℤ ≃* H) :
    e (Multiplicative.ofAdd 1) ≠ 1 := by
  intro eq
  exact (by decide : (1 : ℤ) ≠ 0) (e.injective (eq.trans e.map_one.symm))

/-- Choose finite peripheral coordinates and signed boundary indices
from any actual bipartite tree with infinite cyclic edge groups and
infinite cyclic stabilizers on its cyclic side. -/
theorem Atlas.of_cyclic_action (color : Orbit a → Bool)
    (opposite : ∀ x y, t.Adj x y → color (orbitOf a y) = !(color (orbitOf a x)))
    (finiteV : FiniteOrbits a) (finiteE : FiniteEdgeOrbits a) (no : NoInversion a)
    (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (edge : ∀ e : Edge t, Nonempty (Multiplicative ℤ ≃* Rim (a := a) e))
    (center : ∀ v, color (orbitOf a v) = false → Nonempty (Multiplicative ℤ ≃* Fix a v)) :
    ∃ A : Atlas a, A.side = color := by
  classical
  let d := connectedDomain a
  let ge (e : Edge t) := (edge e).some
  let z (q : EdgeClass a) := ge (representative d q) (Multiplicative.ofAdd 1)
  have live : LiveRims a := fun e => ⟨ge e (Multiplicative.ofAdd 1),int_generator_live (ge e)⟩
  have span (q : EdgeClass a) (x : Rim (a := a) (representative d q)) : ∃ n : ℤ, z q ^ n = x :=
    int_generator_spans (ge (representative d q)) x
  have sides (o : Orbit a) (p : Ports d o) : color (far d o p) = !(color o) := by
    rcases p with ⟨q,h⟩ | ⟨q,h⟩
    · subst o
      exact opposite _ _ (representative d q).edge
    · subst o
      exact opposite _ _ (representative d q).edge.symm
  have coordinate (c : Residues.Circles color) :=
    (center (d.point c.val) (by rw [d.class_point]; exact c.property)).some
  have choices (c : Residues.Circles color) :=
    Residues.data_ d c.val z span tf live no
      (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨coordinate c (Multiplicative.ofAdd 1),
        eq_top_iff.mpr (fun x _ => int_generator_spans (coordinate c) x)⟩)
      ⟨_,int_generator_live (coordinate c)⟩
  choose root index pos options full _ using choices
  have signs (c : Residues.Circles color) (p : Ports d c.val) :
      ∃ b : Bool, valueAtPort d c.val z p = signed b ((root c) ^ index c p) := by
    rcases options c p with positive | negative
    · exact ⟨true,positive⟩
    · exact ⟨false,negative⟩
  choose sign power using signs
  refine ⟨{
    domain := d
    vertices := finiteV
    edges := finiteE
    no := no
    side := color
    alt := sides
    gen := z
    spans := span
    root := root
    infinite := ?_
    full := full
    edgeIndex := index
    positive := pos
    sign := sign
    power := power },rfl⟩
  intro c killed
  have unit : root c = 1 := Subtype.ext (tf _ killed)
  obtain ⟨n,hn⟩ := full c (coordinate c (Multiplicative.ofAdd 1))
  exact int_generator_live (coordinate c) (by rw [← hn,unit,one_zpow])

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.of_cyclic_action
