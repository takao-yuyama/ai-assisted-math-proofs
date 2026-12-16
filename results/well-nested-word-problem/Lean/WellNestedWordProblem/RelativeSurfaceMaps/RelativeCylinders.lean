import WellNestedWordProblem.RelativeSurfaceMaps.RelativeTreeStars
import WNBassAtlasDirections
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t}

/-- A finite bipartite graph of groups over an actual tree. A cyclic
vertex may be terminal. The generator, sign and positive integer of
each cyclic edge inclusion are the integral coordinates of the
inclusion in its cyclic endpoint. -/
structure Atlas (a:Action G V t) where
  domain:Domain a
  vertices:FiniteOrbits a
  edges:FiniteEdgeOrbits a
  no:NoInversion a
  side:Orbit a→Bool
  alt:∀o (i:Ports domain o),side (far domain o i)= !(side o)
  gen:∀q,Rim (a:=a) (representative domain q)
  spans:∀q (x:Rim (a:=a) (representative domain q)),∃n:ℤ,gen q^n=x
  root:(c:Residues.Circles side)→Fix a (domain.point c.val)
  infinite:∀c,¬IsOfFinOrder (root c:G)
  full:∀c (h:Fix a (domain.point c.val)),∃k:ℤ,root c^k=h
  edgeIndex:(c:Residues.Circles side)→Ports domain c.val→ℕ
  positive:∀c i,0<edgeIndex c i
  sign:(c:Residues.Circles side)→Ports domain c.val→Bool
  power:∀c i,valueAtPort domain c.val gen i=signed (sign c i) ((root c)^(edgeIndex c i))
namespace Atlas
variable (A:Atlas a)
abbrev Old:={o:Orbit a // A.side o=true}
abbrev Center:=Residues.Circles A.side
abbrev Port (i:A.Old):=Ports A.domain i.val
abbrev Inc:=(i:A.Old)×A.Port i
include A in
theorem finite_orbits:Finite (Orbit a):=by
  obtain ⟨vs,h⟩:=A.vertices
  apply WNPlane.finite_of_list (vs.map (orbitOf a));intro c
  obtain ⟨v,hv,g,hg⟩:=h (A.domain.point c)
  exact List.mem_map.mpr ⟨v,hv,(orbit_act a g v).symm.trans ((congrArg (orbitOf a) hg).trans (A.domain.class_point c))⟩
noncomputable instance oldFinite:Fintype A.Old:=by let _:=A.finite_orbits;exact Fintype.ofFinite _
noncomputable instance centerFinite:Fintype A.Center:=by let _:=A.finite_orbits;exact Fintype.ofFinite _
noncomputable instance portFinite (i:A.Old):Fintype (A.Port i):=by let _:=finite_edge_classes A.edges;exact Fintype.ofFinite _

noncomputable def target (p:A.Inc):A.Center:=⟨far A.domain p.1.val p.2,by rw [A.alt,p.1.property];rfl⟩
noncomputable abbrev opp (p:A.Inc):=opposite A.domain p.1.val p.2
noncomputable abbrev index (p:A.Inc):=A.edgeIndex (A.target p) (A.opp p)
def oldInc:A.Inc≃OldEnd A.domain A.side where
  toFun p:=⟨⟨p.1.val,p.2⟩,p.1.property⟩
  invFun p:=⟨⟨p.val.1,p.property⟩,p.val.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
noncomputable def flip:A.Inc≃(c:A.Center)×Ports A.domain c.val:=
  (A.oldInc.trans (crossing A.domain A.side A.alt)).trans
    {toFun:=fun p=>⟨⟨p.val.1,p.property⟩,p.val.2⟩,invFun:=fun p=>⟨⟨p.1.val,p.2⟩,p.1.property⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
abbrev Located:=(c:A.Center)×(i:Ports A.domain c.val)×Fin (A.edgeIndex c i)
noncomputable def directions:Directions A.index≃A.Located:=
  let carrier (p:(c:A.Center)×Ports A.domain c.val):=Fin (A.edgeIndex p.1 p.2)
  let u:Directions A.index≃(p:(c:A.Center)×Ports A.domain c.val)×carrier p:=Equiv.sigmaCongr A.flip (fun _=>Equiv.refl _)
  u.trans {toFun:=fun q=>⟨q.1.1,q.1.2,q.2⟩,invFun:=fun q=>⟨⟨q.1,q.2.1⟩,q.2.2⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}

theorem enumerated (c:A.Center):Function.Bijective (Residues.enumerate A.domain c.val (A.root c) (A.edgeIndex c)):=by
  have span (i:Ports A.domain c.val):Subgroup.zpowers (A.root c^(A.edgeIndex c i))=Subgroup.zpowers (valueAtPort A.domain c.val A.gen i):=by
    rw [A.power c i];cases s:A.sign c i <;>simp [signed,Subgroup.zpowers_inv]
  have one:Function.Injective (fun z:ℤ=>A.root c^z):=by
    intro m n h
    exact injective_zpow_iff_not_isOfFinOrder.mpr (A.infinite c) (congrArg Subtype.val h)
  exact Residues.catalog A.domain c.val A.gen (A.root c) (A.edgeIndex c) (fun i=>by simpa only [zpow_natCast] using span i) A.spans A.no one (A.full c) (A.positive c)
noncomputable def positions:Directions A.index≃(c:A.Center)×{v:V // t.Adj (A.domain.point c.val) v}:=
  A.directions.trans (Equiv.sigmaCongrRight (fun c=>Equiv.ofBijective _ (A.enumerated c)))
noncomputable abbrev point (q:Directions A.index):=(A.positions q).2.val
theorem apart {p q:Directions A.index} (eq:A.target p.1=A.target q.1) (different:p≠q):A.point p≠A.point q:=by
  intro h
  apply different;apply A.positions.injective
  have fst:(A.positions p).1=(A.positions q).1:=eq
  change (A.positions p).2.val=(A.positions q).2.val at h
  generalize A.positions p=x at fst h ⊢
  generalize A.positions q=y at fst h ⊢
  obtain ⟨c,x⟩:=x;obtain ⟨b,y⟩:=y;cases fst
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
#print axioms enumerated
end Atlas
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
