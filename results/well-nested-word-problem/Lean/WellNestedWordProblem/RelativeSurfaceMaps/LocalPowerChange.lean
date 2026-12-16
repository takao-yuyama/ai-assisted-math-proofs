import WellNestedWordProblem.RelativeSurfaceMaps.PowerMass
import WellNestedWordProblem.RelativeSurfaceMaps.PoweredQuadraticFamily
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
variable {H G I J K:Type} [Group H] [Group G] {a:I→H} {r:K→G}
theorem Hom.liveRim (F:Hom a r) (live:∀i,Function.Injective (fun z:ℤ=>(a i)^z)) (k:K):
    Function.Injective (fun z:ℤ=>(r k)^z):=by
  intro x y eq
  have h:=congrArg F.hom eq
  change F.hom ((r k)^x)=F.hom ((r k)^y) at h
  rw [map_zpow,map_zpow,F.reads] at h
  let b:=signed (F.sign k) (a (F.port k))
  change ((MulAut.conj (F.turn k)) (b^F.degree k))^x=((MulAut.conj (F.turn k)) (b^F.degree k))^y at h
  rw [←map_zpow,←map_zpow] at h
  have power:=(MulAut.conj (F.turn k)).injective h
  rw [←zpow_natCast b,←zpow_mul,←zpow_mul] at power
  have exp:(F.degree k:ℤ)*x=(F.degree k:ℤ)*y:=(live (F.port k)) (by
    cases e:F.sign k <;> simpa only [b,e,signed,Bool.false_eq_true,ite_false,ite_true,inv_zpow,inv_inj] using power)
  exact mul_left_cancel₀ (by exact_mod_cast (F.positive k).ne') exp

variable [Fintype J] [Fintype K] (C:QuadraticChart a K) (p:J→I) (d:J→ℕ)
structure Refinement where
  G:Type
  [group:Group G]
  U:Type
  [finite:Fintype U]
  symbols:U→G
  Q:QuadraticFamily symbols
  F:Hom (Cover.powered a p d) symbols
  index:ℕ
  positive:0 < index
  two:Q.sheets=2
  defect:Q.defect=2*(index:ℤ)*((Nat.card C.X:ℤ)-1)
  mass:∀j,total F.port F.degree j=index*total C.map.port C.map.degree (p j)
attribute [instance] Refinement.finite Refinement.group

theorem local_change (live:∀i,Function.Injective (fun z:ℤ=>(a i)^z))
    (all:Function.Surjective p) (pos:∀j,0<d j):Nonempty (Refinement C p d):=by
  classical
  let rec_ (k:K):=value FreeGroup.of (C.word k)
  have inf (k:K):Function.Injective (fun z:ℤ=>(rec_ k)^z):=C.map.liveRim live k
  have never (k:K):rec_ k≠1:=by
    intro h;have contra:(0:ℤ)=1:=inf k (by simp [h]);omega
  let D:=∏j,d j
  let _ :NeZero D:=⟨(Finset.prod_pos (fun j _=>pos j)).ne'⟩
  obtain ⟨T,_,q,period⟩:=WellNestedWordProblem.RelativeSurfaceMaps.CyclicCover.finite_permutation_cover rec_ never D
  let π:=q.rangeRestrict
  let sur:=q.rangeRestrict_surjective
  let sr:=Cover.rim π sur rec_
  let R:=C.map.comp (Cover.map π sur rec_)
  have clear (j:J) (k:Cover.Elevation π rec_) (_:R.port k=p j):d j∣R.degree k:=by
    have eq:orderOf (π (rec_ k.1))=orderOf (q (rec_ k.1)):=Subgroup.orderOf_mk _ _
    have dv:d j∣orderOf (π (rec_ k.1)):=eq.symm ▸ (Finset.dvd_prod_of_mem d (Finset.mem_univ j)).trans (period k.1)
    exact dvd_mul_of_dvd_right dv (C.map.degree k.1)
  let raw:=sr∘phaseSource R p d
  let P:Parallel sr raw:={
    project:=phaseSource R p d,onto:=phase_onto R p d all pos,hom:=MonoidHom.id _,injective:=Function.injective_id,
    direction:=fun _=>true,turn:=fun _=>1,reads:=fun _=>by simp [raw,signed],live:=Cover.live π sur rec_ inf}
  obtain ⟨Q,two,defect⟩:=Cover.quadratic_chart C.word C.once π sur P
  refine ⟨⟨π.ker,Phase R p d,raw,Q,R.phaseMap p d live clear,Fintype.card q.range,Fintype.card_pos,two,defect,?_⟩⟩
  intro j
  rw [phase_mass R p d live clear]
  exact covered_mass C.map π sur (p j)
#print axioms local_change
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
