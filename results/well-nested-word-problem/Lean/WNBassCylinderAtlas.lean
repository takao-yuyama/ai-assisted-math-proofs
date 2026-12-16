import WNBassCylinderDegreeAtlas
import WNBassQuasiconvexLeaf
import WNBassFoldedDegreeFamily
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance

/-- A marked, finite quotient of the actual bipartite tree of
cylinders, with one choice of generators for all its edge groups. -/
structure CylinderAtlas (G:Type) [Group G] where
  V:Type
  t:Rooted V
  a:Action G V t
  d:Domain a
  vertices:FiniteOrbits a
  edges:FiniteEdgeOrbits a
  no:NoInversion a
  unfixed:¬∃v,∀g,a.act g v=v
  side:Orbit a→Bool
  alternate:∀o (i:Ports d o),side (far d o i) = !(side o)
  z:∀q:EdgeClass a,Rim (a:=a) (representative d q)
  spans:∀q (x:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=x
  hasLeaf:∃o,side o=true
  chart:∀o,side o=true→∃b:Built d o,b.leaf.generator=z
  base:(c:Residues.Circles side)→Fix a (d.point c.val)
  index:(c:Residues.Circles side)→Ports d c.val→ℕ
  positive:∀c i,0 < index c i
  power:∀c i,valueAtPort d c.val z i=(base c)^(index c i) ∨ valueAtPort d c.val z i=((base c)^(index c i))⁻¹
  infinite:∀c,MullerSchupp.ParentCosets.InfiniteOrder (base c:G)
  enumerates:∀c,Function.Bijective (Residues.enumerate d c.val (base c) (index c))
  depth:∀c,2≤WellNestedWordProblem.SurfaceGraph.Seam.depth (WellNestedWordProblem.SurfaceGraph.Seam.whereAt (Residues.circleOf d side alternate) (Residues.order d side alternate index)) c

variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
open WellNestedWordProblem.BassSerre.Cylinders
theorem nonabelian_cylinder_atlas (mark:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1}) (one:OneEnded ev)
    (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G)
    (vs:FiniteOrbits a) (es:FiniteEdgeOrbits a) (nf:¬∃v,∀g,a.act g v=v)
    (circle:∀x y,t.Adj x y→(letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G))))
    (free:∀v,IsFreeGroup (Fix a v)): ∃D:CylinderAtlas G,∀o,D.side o=true→¬IsMulCommutative (Fix D.a (D.d.point o)):=by
  classical
  let m:Marking ev:=⟨mark.letters,mark.all,mark.generates⟩
  have live:=live_of_nontorsion tf (geometric_live circle)
  have c:=geometric_edges circle
  obtain ⟨q,non⟩:=nonabelian_vertex (connectedDomain a) mark wp nf live bad
  let v:V:=(connectedDomain a).point q
  have keep:=surviving_vertex live c m wp tf bad nf v non
  let A:=coreAction live c m wp v keep
  let d:=connectedDomain A
  let side:=Cylinders.side live c m wp v keep d
  have flips:=alternates live c m wp v keep d
  have finite:=core_finite live c m wp v keep vs es
  obtain ⟨z,span,charts⟩:=core_charts live c m wp v keep tf d mark one vs es free
  obtain ⟨g,n,pos,sg,inf,enum,depth⟩:=degree_atlas live c m wp v keep d tf z span finite.2
  refine ⟨⟨_,_,A,d,finite.1,finite.2,core_noflip live c m wp v keep,core_unfixed live c m wp v keep tf bad nf,
    side,flips,z,span,?_,?_,g,n,pos,sg,inf,enum,depth⟩,?_⟩
  · let x:CoreNode live v keep:=⟨⟨.inl v,keep⟩,trivial⟩
    exact ⟨orbitOf A x,located_side live c m wp v keep d x⟩
  · intro o old
    obtain ⟨w,eq⟩:=left_site live v keep old
    obtain ⟨X,ft,dc,_,basis,W,hw⟩:=charts o w eq
    exact ⟨{Alphabet:=X,finite:=ft,dec:=dc,basis:=basis,leaf:=W},hw⟩

  · intro o old
    obtain ⟨w,eq⟩:=left_site live v keep old
    change ¬IsMulCommutative (Fix A (d.point o))
    rw [old_fix live c m wp v keep eq]
    exact core_nonabelian live m wp v keep eq

theorem cylinder_atlas (mark:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1}) (one:OneEnded ev)
    (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G)
    (vs:FiniteOrbits a) (es:FiniteEdgeOrbits a) (nf:¬∃v,∀g,a.act g v=v)
    (circle:∀x y,t.Adj x y→(letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G))))
    (free:∀v,IsFreeGroup (Fix a v)): Nonempty (CylinderAtlas G):=by
  obtain ⟨D,_⟩:=nonabelian_cylinder_atlas mark wp one tf bad vs es nf circle free
  exact ⟨D⟩

#print axioms nonabelian_cylinder_atlas
#print axioms cylinder_atlas
end WellNestedWordProblem.BassSerre.CyclicVertex
