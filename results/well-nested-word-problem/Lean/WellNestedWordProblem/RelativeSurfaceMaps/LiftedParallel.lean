import WellNestedWordProblem.RelativeSurfaceMaps.CoverPowers
import WellNestedWordProblem.RelativeSurfaceMaps.ParallelSurfaces

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon
variable {G Q I J:Type} [Group G] [Group Q] [Fintype Q] [Fintype I] [Fintype J]
variable (π:G→*Q) (onto:Function.Surjective π) (r:I→G) (p:J→I) (d:J→ℕ)

noncomputable def parallel (all:Function.Surjective p)
    (unbounded:∀i,Function.Injective (fun z:ℤ=>(r i)^z)) (pos:∀j,0<d j)
    (enough:∀j,d j∣orderOf (π (r (p j)))):
    Parallel (rim π onto r) (rim π onto (powered r p d)) where
  project:=lower π r p d
  onto:=lower_onto π r p d all
  hom:=MonoidHom.id _
  injective:=Function.injective_id
  direction _:=true
  turn x:=(align π onto r p d pos enough x).choose⁻¹
  reads x:=by
    have hn:rim π onto (powered r p d) x=(align π onto r p d pos enough x).choose*rim π onto r (lower π r p d x)*(align π onto r p d pos enough x).choose⁻¹:=(align π onto r p d pos enough x).choose_spec
    change rim π onto r _=_*rim π onto (powered r p d) x*_
    let u:=(align π onto r p d pos enough x).choose
    simpa [u,mul_assoc] using (congrArg (fun z=>u⁻¹*z*u) hn).symm
  live x:=live π onto r unbounded x

/-- All original multiplicities become one on the actual elevated
peripheral loops of a finite, normal cover. -/
theorem exists_parallel {E:Type} [DecidableEq E] (f:G→*FreeGroup E) (faithful:Function.Injective f)
    (all:Function.Surjective p) (unbounded:∀i,Function.Injective (fun z:ℤ=>(r i)^z))
    (pos:∀j,0<d j):
    ∃(T:Type) (_:Group T) (_:Fintype T) (φ:G→*T) (surj:Function.Surjective φ),
      Nonempty (Parallel (rim φ surj r) (rim φ surj (powered r p d))):=by
  classical
  let D:=∏j,d j
  let _ :NeZero D:=⟨(Finset.prod_pos (fun j _=>pos j)).ne'⟩
  have non (i:I):f (r i)≠1:=by
    intro eq
    have dead:r i=1:=faithful (eq.trans f.map_one.symm)
    have contra:(0:ℤ)=1:=unbounded i (by simp [dead])
    omega
  obtain ⟨S,sFin,ψ,orders⟩:=WellNestedWordProblem.RelativeSurfaceMaps.CyclicCover.finite_permutation_cover (fun i=>f (r i)) non D
  let ρ:=ψ.comp f
  let φ:=ρ.rangeRestrict
  have enough (j:J):d j∣orderOf (φ (r (p j))):=by
    have eq:orderOf (φ (r (p j)))=orderOf (ρ (r (p j))):=Subgroup.orderOf_mk _ _
    exact eq.symm ▸ (Finset.dvd_prod_of_mem d (Finset.mem_univ j)).trans (orders (p j))
  exact ⟨ρ.range,inferInstance,inferInstance,φ,ρ.rangeRestrict_surjective,
    ⟨parallel φ ρ.rangeRestrict_surjective r p d all unbounded pos enough⟩⟩

#print axioms exists_parallel
end WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover
