import WellNestedWordProblem.RelativeSurfaceMaps.VertexQuotients
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeCylinders

namespace WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors Function
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
open WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (A:Atlas a)

/-- Reduction modulo m in the actual generator coordinate at a cyclic
vertex. The coordinate preserves the selected generator including
its sign. -/
theorem cyclic_residue (c:A.Center) (m:ℕ):
    ∃φ:Fix a (A.domain.point c.val)→*Multiplicative (ZMod m),Surjective φ ∧
      ∀k:ℕ,m∣k→φ (A.root c^k)=1:=by
  let H:=Fix a (A.domain.point c.val)
  let g:H:=A.root c
  have inf:¬IsOfFinOrder g:=by
    intro h
    obtain ⟨k,pos,hk⟩:=h.exists_pow_eq_one
    exact A.infinite c (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pos,congrArg Subtype.val hk⟩)
  let z:=zpowersHom H g
  have inj:Injective z:=by
    intro x y h
    change g^x.toAdd=g^y.toAdd at h
    exact congrArg Multiplicative.ofAdd (injective_zpow_iff_not_isOfFinOrder.mpr inf h)
  have sur:Surjective z:=by intro v;obtain ⟨n,eq⟩:=A.full c v;exact ⟨Multiplicative.ofAdd n,eq⟩
  let e:=MulEquiv.ofBijective z ⟨inj,sur⟩
  let reduce:Multiplicative ℤ→*Multiplicative (ZMod m):=(Int.castAddHom (ZMod m)).toMultiplicative
  let φ:=reduce.comp e.symm.toMonoidHom
  have read (j:ℤ):φ (g^j)=Multiplicative.ofAdd (j:ZMod m):=by
    change reduce (e.symm (e (Multiplicative.ofAdd j)))=_
    rw [e.symm_apply_apply];rfl
  refine ⟨φ,?_,?_⟩
  · intro y
    obtain ⟨j,hj⟩:=ZMod.intCast_surjective y.toAdd
    exact ⟨g^j,(read j).trans (congrArg Multiplicative.ofAdd hj)⟩
  · intro k hk
    change φ (g^k)=1
    rw [←zpow_natCast,read]
    exact congrArg Multiplicative.ofAdd (by exact_mod_cast (ZMod.natCast_eq_zero_iff k m).mpr hk)

/-- Every selected cylinder with a nontrivial common divisor of all
its incident edge indices contributes a nontrivial free factor of a
quotient. The factor bound is uniform over all such actions of G. -/
theorem indexed_centers (keep:Orbit a→Prop) (centred:∀i:{v // keep v},A.side i.val=false)
    (n:{v // keep v}→ℕ) (big:∀i,1<n i)
    (divides:∀(i:{v // keep v})(p:Ports A.domain i.val),n i∣A.edgeIndex ⟨i.val,centred i⟩ p)
    (s:Finset G) (dense:Subgroup.closure (s:Set G)=⊤):
    Nat.card {v // keep v}≤2*s.card:=by
  classical
  let _:=A.finite_orbits
  let _ (i:{v // keep v}):NeZero (n i):=⟨by have:=big i;omega⟩
  let _ (i:{v // keep v}):Fact (1<n i):=⟨big i⟩
  let center (i:{v // keep v}):A.Center:=⟨i.val,centred i⟩
  let Q (i:{v // keep v}):=Multiplicative (ZMod (n i))
  choose f onto power using fun i:{v // keep v}=>cyclic_residue A (center i) (n i)
  have kill (i:{v // keep v})(p:Ports A.domain i.val):f i (valueAtPort A.domain i.val A.gen p)=1:=by
    rw [A.power (center i) p]
    have pw:f i (A.root (center i)^A.edgeIndex (center i) p)=1:=power i _ (divides i p)
    cases h:A.sign (center i) p
    · exact (map_inv _ _).trans ((congrArg Inv.inv pw).trans inv_one)
    · exact pw
  obtain ⟨φ,hφ,_⟩:=vertex_quotient A.domain keep Q f A.no A.gen A.spans onto kill
  exact finite_factors Q φ hφ s dense

#print axioms cyclic_residue
#print axioms indexed_centers
end WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
