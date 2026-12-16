import WellNestedWordProblem.RelativeSurfaceMaps.PoweredQuadraticFamily
import WellNestedWordProblem.RelativeSurfaceMaps.SignedPeripheralMaps

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
variable {G H J:Type} [Group G] [Group H] [Fintype J]

/-- From a connected compact orientable surface whose boundary classes
carry the marked peripheral powers, construct the essential quadratic
spines needed at an actual vertex. The ratio of rank defect to degree
is exactly the negative Euler characteristic of the surface. -/
theorem powered_surface (m:Model G g (b+1)) (p:J→Fin (b+1)) (all:Function.Surjective p)
    (d:J→ℕ) (pos:∀j,0<d j) (a:J→H) (f:G→*H) (inj:Function.Injective f)
    (live:∀i,Function.Injective (fun z:ℤ=>(m.generators.boundary i)^z))
    (sg:J→Bool) (t:J→H)
    (reads:∀j,f ((m.generators.boundary (p j))^(d j))=t j*signed (sg j) (a j)*(t j)⁻¹):
    ∃S:QuadraticFamily a,S.defect=(S.sheets:ℤ)*(2*(g:ℤ)+b-1):=by
  classical
  let X:=WellNestedWordProblem.SurfaceGraph.Name g b
  let W:Rim.Faces b→Word X:=Rim.words
  let β:FreeGroup X≃*G:=(freePiece m).symm
  let q:J→Rim.Faces b:=Rim.index.symm∘p
  let r (i:Rim.Faces b):=value FreeGroup.of (W i)
  have raw (i:Rim.Faces b):β (r i)=(m.generators.boundary (Rim.index i))⁻¹:=by
    apply (freePiece m).injective
    rw [map_inv,Rim.free_boundary]
    exact ((freePiece m).apply_symm_apply _).trans (Rim.peripheral i)
  have unbounded (i:Rim.Faces b):Function.Injective (fun z:ℤ=>(r i)^z):=by
    intro k l he
    have eq:=congrArg β he
    change β ((r i)^k)=β ((r i)^l) at eq
    apply live (Rim.index i)
    simpa only [map_zpow,raw,inv_zpow,inv_inj] using eq
  let f':=f.comp β.toMonoidHom
  let u:=Cover.powered r q d
  have spelled (j:J):f' (u j)=t j*signed (!(sg j)) (a j)*(t j)⁻¹:=by
    calc f' (u j)= (f ((m.generators.boundary (p j))^(d j)))⁻¹:=by
            change f (β ((r (q j))^(d j)))=_
            rw [map_pow,raw];simp [q,inv_pow]
         _ = _:=by rw [reads,signed_flip];group
  let F:=Hom.signedLabels u a f' (inj.comp β.injective) (fun j=>!(sg j)) t spelled
  obtain ⟨Q,ratio⟩:=powered_quadratic W Rim.complete unbounded q (Rim.index.symm.surjective.comp all) d pos
  let S:=Q.post F 1 (by decide) (fun j=>id_degree j)
  refine ⟨S,?_⟩
  change Q.defect=((1*Q.sheets:ℕ):ℤ)*_
  rw [ratio,one_mul]
  have size:Nat.card X=g+g+b:=by simp [X,WellNestedWordProblem.SurfaceGraph.Name]
  rw [size];push_cast;ring
#print axioms powered_surface
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
