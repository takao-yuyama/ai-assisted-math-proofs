import WellNestedWordProblem.RelativeSurfaceMaps.RelativeTreePieces
import WellNestedWordProblem.RelativeSurfaceMaps.GeometricMultiword
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam WellNestedWordProblem.RelativeSurfaceMaps.Rotation
attribute [local instance] WNPlane.projectInstance
variable {G V J:Type} [Group G] {t:Rooted V} {a:Action G V t} (A:Atlas a)

noncomputable def neighbors (c:A.Center):Fiber (whereAt A.target A.index) c≃{v:V // t.Adj (A.domain.point c.val) v}:=
  (restrictEquiv A.positions (whereAt A.target A.index) Sigma.fst (fun _=>rfl) c).trans
    {toFun:=fun x=>x.property ▸ x.val.2,invFun:=fun y=>⟨⟨c,y⟩,rfl⟩,left_inv:=by rintro ⟨⟨v,y⟩,rfl⟩;rfl,right_inv:=fun _=>rfl}

theorem onto [Nontrivial V]:Function.Surjective A.target:=by
  intro c
  have adj:∃v,t.Adj (A.domain.point c.val) v:=by
    by_cases h:A.domain.point c.val=t.root
    · obtain ⟨v,ne⟩:=exists_ne t.root
      simpa only [h] using root_neighbor v ne
    · exact ⟨t.parent _,Or.inl ⟨h,rfl⟩⟩
  obtain ⟨v,hv⟩:=adj
  let q:=(A.neighbors c).symm ⟨v,hv⟩
  exact ⟨q.val.1,q.property⟩

theorem relative_tree_family [Nontrivial V] [Fintype J] {E:Type} [Fintype E] [DecidableEq E] (basis:G≃*FreeGroup E)
    (marked:A.Center→Prop)
    (valence:∀c,¬marked c→Nontrivial {v:V // t.Adj (A.domain.point c.val) v})
    (local_:∀i:A.Old,Nonempty (QuadraticFamily (valueAtPort A.domain i.val A.gen)))
    (p:J→Mark marked) (d:J→ℕ) (covers:Function.Surjective p) (pos:∀j,0<d j)
    (labels:J→G) (sign:J→Bool) (turn:J→G) (conj:∀j,(A.root (p j).val:G)^d j=turn j*signed (sign j) (labels j)*(turn j)⁻¹):
    Nonempty (QuadraticFamily labels):=by
  classical
  let Q (i:A.Old):=Classical.choice (local_ i)
  let _ (i:Sample A Q):Nonempty (Rims A Q i):=i.2.2.property
  let many (c:A.Center) (h:¬marked c):Nontrivial (Fiber (whereAt A.target A.index) c):=by
    let _ :=valence c h
    exact (A.neighbors c).symm.injective.nontrivial
  let B:=pieces A Q
  obtain ⟨F,_,_,_,_⟩:=geometric_multiword B basis marked A.onto many (∏i,(Q i).sheets) (Finset.prod_pos (fun i _=>(Q i).positive)) (mass A Q) p d covers pos labels sign turn conj
  exact ⟨F⟩

#print axioms relative_tree_family
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
