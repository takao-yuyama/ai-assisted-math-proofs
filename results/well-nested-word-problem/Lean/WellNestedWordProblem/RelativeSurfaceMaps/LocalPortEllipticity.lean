import WellNestedWordProblem.RelativeSurfaceMaps.ExplicitRelativeCyclicActions
import WellNestedWordProblem.RelativeSurfaceMaps.TerminalRefinement
import WNBassGermCoverage

/-! Actual incident edge stabilizers are conjugates of the cyclic
subgroups represented at the ports of an atlas vertex. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
attribute [local instance] WNPlane.projectInstance

variable {G V U : Type} [Group G] {t : Rooted V} {a : Action G V t} {r : Rooted U}
variable (A : Atlas a)

/-- There is a common fixed point for each actual incident edge
stabilizer as soon as the specified port elements are elliptic. -/
theorem atlas_ports_elliptic (o : A.Old) (c : Action (Fix a (A.domain.point o.val)) U r)
    (fixed : ∀ p : A.Port o, ∃ u, c.act (A.rim o p) u = u)
    (e : Edge t) (h : orbitOf a e.src = o.val) :
    ∃ u, ∀ x : Rim (a := a) e,
      c.act (cast (congrArg (fun q : Orbit a => (Fix a (A.domain.point q) : Type)) h)
        (leftRim A.domain e x)) u = u := by
  let d := A.domain
  let k := coord d e.src
  let y := a.act k⁻¹ e.dst
  have adj : t.Adj (d.point o.val) y := by
    have move := a.edge k⁻¹ e.edge
    change t.Adj (a.act (coord d e.src)⁻¹ e.src) y at move
    rw [reverse_location] at move
    simpa only [home,h] using move
  obtain ⟨p,b,arrives⟩ := germ_cover d o.val y adj
  obtain ⟨v,fv⟩ := fixed p
  refine ⟨c.act b v,fun x => ?_⟩
  let u : Fix a (d.point o.val) := cast
    (congrArg (fun q : Orbit a => (Fix a (A.domain.point q) : Type)) h) (leftRim d e x)
  have value : (u : G) = k⁻¹ * (x : G) * k := by
    generalize o.val = q at h u
    subst q
    rfl
  have onY : a.act (u : G) y = y := by
    rw [value]
    change a.act (k⁻¹ * (x : G) * k) (a.act k⁻¹ e.dst) = a.act k⁻¹ e.dst
    rw [← act_mul,mul_inv_cancel_right,act_mul,x.property.2]
  let vtx := (germ d o.val p).dst
  have after : a.act ((b⁻¹ * u * b : Fix a (d.point o.val)) : G) vtx = vtx := by
    change a.act ((b : G)⁻¹ * (u : G) * (b : G)) vtx = vtx
    rw [act_mul,(show a.act (b : G) vtx = y from arrives),act_mul,onY,← arrives,←act_mul,
      inv_mul_cancel,act_one]
  have mem := germ_stabilizer d o.val A.gen A.spans p (b⁻¹ * u * b) after
  have powFixed : Subgroup.zpowers (A.rim o p) ≤ Fix c v := Subgroup.zpowers_le.mpr fv
  have fixPow := powFixed mem
  change c.act (b⁻¹ * u * b) v = v at fixPow
  change c.act u (c.act b v) = c.act b v
  rw [← act_mul,show u * b = b * (b⁻¹ * u * b) by group,act_mul,fixPow]

include A in
/-- In a torsion-free atlas group every edge stabilizer is infinite cyclic. -/
theorem atlas_edge_cyclic (torsionFree : ∀ x : G, IsOfFinOrder x → x = 1) (e : Edge t) :
    Nonempty (Multiplicative ℤ ≃* Rim (a := a) e) := by
  let d := A.domain
  obtain ⟨q,g,b,rfl⟩ := presented d e
  have nonzero : A.gen q ≠ 1 := by
    intro trivial
    -- The representative and its reversal give the two possible cyclic endpoints.
    have powers (c : A.Center) (j : Ports d c.val) (zero : valueAtPort d c.val A.gen j = 1) : False := by
      have h := A.power c j
      rw [zero] at h
      have fin : IsOfFinOrder ((signed (A.sign c j) ((A.root c) ^ A.edgeIndex c j)) :
          Fix a (d.point c.val)) := by
        rw [← h]
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by rw [one_pow]⟩
      have fin := map_finite (Fix a (d.point c.val)).subtype fin
      have fin : IsOfFinOrder ((A.root c : G) ^ A.edgeIndex c j) := by
        cases s : A.sign c j <;>
          simpa [s,signed,isOfFinOrder_inv_iff] using fin
      exact A.infinite c (fin.of_pow (A.positive c j).ne')
    by_cases hs : A.side (orbitOf a (representative d q).src) = false
    · apply powers ⟨_,hs⟩ (.inl ⟨q,rfl⟩)
      change leftRim d (representative d q) (A.gen q) = 1
      rw [trivial,map_one]
    · have ht : A.side (orbitOf a (representative d q).src) = true := Bool.eq_true_of_not_eq_false hs
      have other := A.alt (orbitOf a (representative d q).src) (.inl ⟨q,rfl⟩)
      rw [ht] at other
      apply powers ⟨_,other⟩ (.inr ⟨q,rfl⟩)
      change rightRim d (representative d q) (A.gen q) = 1
      rw [trivial,map_one]
  have infinite : ¬ IsOfFinOrder (A.gen q) := by
    intro fin
    exact nonzero (Subtype.ext (torsionFree _ (map_finite (Rim (a := a) (representative d q)).subtype fin)))
  let f := zpowersHom (Rim (a := a) (representative d q)) (A.gen q)
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact congrArg Multiplicative.ofAdd (injective_zpow_iff_not_isOfFinOrder.mpr infinite eq)
    · intro x
      obtain ⟨n,hn⟩ := A.spans q x
      exact ⟨Multiplicative.ofAdd n,hn⟩
  let m := (Rim (a := a) (representative d q)).equivMapOfInjective
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  rw [rim_points]
  exact ⟨(MulEquiv.ofBijective f bij).trans m⟩

#print axioms atlas_ports_elliptic
#print axioms atlas_edge_cyclic
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
