import WellNestedWordProblem.RelativeSurfaceMaps.EdgeSupport
import WellNestedWordProblem.RelativeSurfaceMaps.UniformVertexSupport

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (A : Atlas a)
variable (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))

theorem root_live (c : A.Center) : (A.root c : G) ≠ 1 := by
  intro h
  exact A.infinite c (h ▸ IsOfFinOrder.one)

private theorem root_commutes (c : A.Center) (x : Fix a (A.domain.point c.val)) :
    Commute (x : G) (A.root c : G) := by
  obtain ⟨n, eq⟩ := A.full c x
  have r : (A.root c : G) ^ n = (x : G) := congrArg Subtype.val eq
  rw [← r]
  exact (Commute.refl _).zpow_left n

include cyclic in
private theorem direction_at_center (v : V) (c : A.Center) (eq : orbitOf a v = c.val)
    (g : G) (ne : g ≠ 1) (fixed : g ∈ Fix a v) :
    direction g = direction (A.root c : G) := by
  let k := coord A.domain v
  let f := (MulAut.conj k⁻¹)
  have reach : a.act k (A.domain.point c.val) = v := by
    rw [←eq]
    exact locates A.domain v
  have undo : a.act k⁻¹ v = A.domain.point c.val := by
    rw [←reach, ←act_mul, inv_mul_cancel, act_one]
  have old := Cylinders.conjugate_fixes (a := a) k⁻¹ fixed
  rw [undo] at old
  let x : Fix a (A.domain.point c.val) := ⟨f g, old⟩
  have nz : (x : G) ≠ 1 := fun h => ne (f.injective (h.trans f.map_one.symm))
  rw [←conjugate_direction k⁻¹ g]
  exact same_direction cyclic nz (A.root_live c) (A.root_commutes c x)

theorem live_center_port (c : A.Center) (i : Ports A.domain c.val) :
    (valueAtPort A.domain c.val A.gen i : G) ≠ 1 := by
  intro h
  have pw : ((A.root c : G) ^ A.edgeIndex c i) = 1 := by
    have exactValue := congrArg Subtype.val (A.power c i)
    change _ = (signed (A.sign c i) ((A.root c) ^ A.edgeIndex c i) : Fix a (A.domain.point c.val)).val at exactValue
    rw [h] at exactValue
    cases bit : A.sign c i <;> simpa [signed, bit] using exactValue.symm
  exact A.infinite c (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, A.positive c i, pw⟩)

include cyclic in
/-- The set of ambient directions of actual cyclic edges is exactly
the range of the center directions when every center has a port. -/
theorem edge_support_eq (nonempty : ∀ c : A.Center, Nonempty (Ports A.domain c.val)) :
    edgeSupport a = Set.range (fun c : A.Center => direction (A.root c : G)) := by
  ext q
  constructor
  · rintro ⟨e, g, ne, h, rfl⟩
    obtain ⟨w, wn, hw, name⟩ := represented a A.domain e g ne h
    let r := representative A.domain (orbitEdge a e)
    let p : Ports A.domain (orbitOf a r.src) := .inl ⟨orbitEdge a e, rfl⟩
    have unequal : A.side (orbitOf a r.dst) = !(A.side (orbitOf a r.src)) :=
      A.alt (orbitOf a r.src) p
    cases b : A.side (orbitOf a r.src) with
    | false =>
      let c : A.Center := ⟨orbitOf a r.src, b⟩
      exact ⟨c, (A.direction_at_center cyclic r.src c rfl w wn hw.1).symm.trans name⟩
    | true =>
      have second : A.side (orbitOf a r.dst) = false := unequal.trans (by rw [b]; rfl)
      let c : A.Center := ⟨orbitOf a r.dst, second⟩
      exact ⟨c, (A.direction_at_center cyclic r.dst c rfl w wn hw.2).symm.trans name⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨i⟩ := nonempty c
    let e := germ A.domain c.val i
    let x := valueAtPort A.domain c.val A.gen i
    have nx := A.live_center_port c i
    have fx : (x : G) ∈ Rim (a := a) e := by
      refine ⟨?_, rim_moves A.domain c.val A.gen i⟩
      change a.act (x : G) e.src = e.src
      rw [show e.src = A.domain.point c.val from starts A.domain c.val i]
      exact x.property
    exact ⟨e, x, nx, fx, same_direction cyclic nx (A.root_live c) (A.root_commutes c x)⟩

noncomputable def support : Finset (Class G) := open Classical in
  Finset.univ.image (fun c : A.Center => direction (A.root c : G))

theorem support_card : (A.support).card ≤ Nat.card A.Center := by
  classical
  simpa [support, Nat.card_eq_fintype_card] using Finset.card_image_le
    (s := (Finset.univ : Finset A.Center)) (f := fun c => direction (A.root c : G))

include cyclic in
theorem coe_support (nonempty : ∀ c : A.Center, Nonempty (Ports A.domain c.val)) :
    (A.support : Set (Class G)) = edgeSupport a := by
  classical
  rw [A.edge_support_eq cyclic nonempty]
  simp [support]

#print axioms edge_support_eq
#print axioms coe_support
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
