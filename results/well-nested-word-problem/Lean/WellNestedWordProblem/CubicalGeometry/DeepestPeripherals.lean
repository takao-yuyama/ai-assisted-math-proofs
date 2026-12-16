import WellNestedWordProblem.CubicalGeometry.DeepIntersections
import Mathlib.GroupTheory.Commensurable

/-! The setwise stabilizer of a configuration of maximal depth is
exactly the commensurator of its pointwise stabilizer. A finite window
for the cosets gives finitely many representatives for these groups. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open scoped Pointwise
variable (G : Type) {X : Type} [Group G] [MulAction G X] [DecidableEq X]

theorem smul_pointwise (g : G) (c : Finset X) :
    pointwise G (g • c) = (pointwise G c).map (MulAut.conj g).toMonoidHom := by
  ext x
  constructor
  · intro hx
    let y := g⁻¹*x*g
    refine ⟨y,(mem_fixingSubgroup_iff G).mpr ?_,?_⟩
    · intro z hz
      have eq := (mem_fixingSubgroup_iff G).mp hx (g • z) (Finset.smul_mem_smul_finset hz)
      simpa [y,mul_smul] using congrArg (fun w : X => g⁻¹ • w) eq
    · change g * (g⁻¹*x*g) * g⁻¹ = x
      group
  · rintro ⟨y,hy,rfl⟩
    apply (mem_fixingSubgroup_iff G).mpr
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_smul_finset.mp hz
    change (g*y*g⁻¹) • (g • w) = g • w
    simp [mul_smul,(mem_fixingSubgroup_iff G).mp hy w hw]

theorem smul_infinite (g : G) (c : Finset X) (inf_ : Infinite (pointwise G c)) :
    Infinite (pointwise G (g • c)) := by
  rw [smul_pointwise]
  let e := (pointwise G c).equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  exact Infinite.of_injective e e.injective

theorem deepest_commensurator {h : Nat} (height : ∀ c : Finset X, Infinite (pointwise G c) → c.card ≤ h)
    (c : Finset X) (hc : c.card = h) (inf_ : Infinite (pointwise G c)) :
    Subgroup.Commensurable.commensurator (pointwise G c) = setwise G c := by
  ext g
  let P := pointwise G c
  let D := P.map (MulAut.conj g).toMonoidHom
  constructor
  · intro mem
    have comm : D.Commensurable P := mem
    let _ := comm.1
    have _ : (D.subgroupOf P).FiniteIndex := Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
    have large : Infinite (D.subgroupOf P) := by
      by_contra! small
      have fin : Finite P := (Subgroup.finite_iff_finite_and_finiteIndex (D.subgroupOf P)).mpr ⟨small,inferInstance⟩
      exact not_finite P
    have side := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) (pointwise_le G c)
    let into (a : D.subgroupOf P) : (setwise G c ⊓ (setwise G c).map (MulAut.conj g).toMonoidHom : Subgroup G) :=
      ⟨a.val.val, pointwise_le G c a.val.property, side a.property⟩
    have ii := Infinite.of_injective into (fun x y e => Subtype.ext (Subtype.ext
      (congrArg (fun z : (setwise G c ⊓ (setwise G c).map (MulAut.conj g).toMonoidHom : Subgroup G) => z.val) e)))
    exact deepest_malnormal G height hc hc g ii
  · intro mem
    change D.Commensurable P
    have eq : g • c = c := mem
    have deq : D = P := (smul_pointwise G g c).symm.trans (congrArg (pointwise G) eq)
    rw [deq]

/-- There are only finitely many deepest configurations up to translation.
The list of orbit representatives retains the distinct-orbit property
needed to obtain an almost malnormal family of peripheral subgroups. -/
theorem finite_representatives (window : Finset X)
    (center : ∀ c : Finset X, Infinite (pointwise G c) → ∃ g : G, g • c ⊆ window)
    (h : Nat) :
    ∃ S : Finset (Finset X),
      (∀ c ∈ S, c.card = h ∧ Infinite (pointwise G c)) ∧
      (∀ c ∈ S, ∀ d ∈ S, ∀ g : G, g • d = c → d = c) ∧
      ∀ c : Finset X, c.card = h → Infinite (pointwise G c) → ∃ g : G, g • c ∈ S := by
  classical
  let good := window.powerset.filter (fun c => c.card = h ∧ Infinite (pointwise G c))
  let orbit (c : Finset X) : MulAction.orbitRel.Quotient G (Finset X) := Quotient.mk _ c
  let keys := good.image orbit
  have reps (k : keys) : ∃ c ∈ good, orbit c = k.val := Finset.mem_image.mp k.property
  choose at_ mem key using reps
  let S := Finset.univ.image at_
  have orbit_eq {c d : Finset X} {g : G} (e : g • d = c) : orbit c = orbit d :=
    Quotient.eq.mpr ⟨g,e⟩
  refine ⟨S,?_,?_,?_⟩
  · intro c hc
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp (mem k)).2
  · intro c hc d hd g eq
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hd
    have same : l = k := Subtype.ext ((key l).symm.trans ((orbit_eq eq).symm.trans (key k)))
    rw [same]
  · intro c cardinal inf_
    obtain ⟨g,inside⟩ := center c inf_
    have card : (g • c).card = c.card := Finset.card_image_of_injective _ (MulAction.injective g)
    have member : g • c ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inside,card.trans cardinal,smul_infinite G g c inf_⟩
    let k : keys := ⟨orbit (g • c),Finset.mem_image_of_mem orbit member⟩
    have eq : orbit (at_ k) = orbit c := (key k).trans (orbit_eq rfl)
    obtain ⟨s,hs⟩ := Quotient.eq.mp eq
    refine ⟨s,?_⟩
    rw [show s • c = at_ k from hs]
    exact Finset.mem_image_of_mem at_ (Finset.mem_univ k)

#print axioms deepest_commensurator
#print axioms finite_representatives
end WellNestedWordProblem.CubicalGeometry.Depth
