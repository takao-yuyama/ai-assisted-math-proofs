import WellNestedWordProblem.RelativeSurfaceMaps.RelativeCylinders
import WellNestedWordProblem.RelativeSurfaceMaps.BoundaryDegrees
import WellNestedWordProblem.RelativeSurfaceMaps.OccupiedPieces
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (A:Atlas a)
variable (Q:∀i:A.Old,QuadraticFamily (valueAtPort A.domain i.val A.gen))
abbrev Sample:=(i:A.Old)×Fin (copies (fun v=>(Q v).sheets) i)×Occupied (Q i)
abbrev ChartAt (q:Sample A Q):=(Q q.1).piece q.2.2.val
abbrev Names (q:Sample A Q):=(ChartAt A Q q).X
abbrev Rims (q:Sample A Q):=(Q q.1).J q.2.2.val
abbrev Labels:=(q:Sample A Q)×Rims A Q q
abbrev edge (j:Labels A Q):A.Inc:=⟨j.1.1,(ChartAt A Q j.1).map.port j.2⟩
attribute [local instance] Classical.propDecidable

noncomputable def pieces:Pieces a (Names A Q) (Rims A Q) A.Inc A.Center where
  word q:=(ChartAt A Q q).word
  once q:=(ChartAt A Q q).once
  vertexMap q:=hom A.domain q.1.val A.gen (ChartAt A Q q)
  injective q:=Subtype.val_injective.comp (ChartAt A Q q).map.faithful
  node q:=A.domain.point q.1.val
  fix q x:=((ChartAt A Q q).map.hom x).property
  root c:=(A.root c:G)
  unbounded:=A.infinite
  center c:=A.domain.point c.val
  fixed c:=(A.root c).property
  circle:=A.target
  index:=A.index
  ipos p:=A.positive _ _
  port:=edge A Q
  deg j:=(ChartAt A Q j.1).map.degree j.2
  positive j:=(ChartAt A Q j.1).map.positive j.2
  point:=A.point
  adj p:=(A.positions p).2.property.symm
  different _ _ eq ne:=A.apart eq ne
  frame j r:=socketFrame A.domain j.1.1.val (edge A Q j).2 ((ChartAt A Q j.1).map.turn j.2) (A.root (A.target (edge A Q j))) r.val
  sign j:=A.sign (A.target (edge A Q j)) (A.opp (edge A Q j))==(ChartAt A Q j.1).map.sign j.2
  reads j r:=frame_value A.domain j.1.1.val A.gen (ChartAt A Q j.1) j.2 _ _ _ (A.power (A.target (edge A Q j)) (A.opp (edge A Q j))) r.val
  approach j r:=socket_direction A.domain _ _ _ _ r.val
  neighbor q:=RelativeTree.neighbor A.domain q.1.val A.gen (ChartAt A Q q)
  lands j r:=socket_center A.domain _ _ _ _ r.val
  stars q:=RelativeTree.stars A.domain q.1.val A.gen (ChartAt A Q q) A.no A.spans

abbrev Face (i:A.Old):=(v:Occupied (Q i))×(Q i).J v.val
noncomputable def unpack:Labels A Q≃Seam.Copies (Face:=Face A Q) (fun i=>(Q i).sheets) where
  toFun | ⟨⟨v,t,w⟩,j⟩=>⟨v,t,w,j⟩
  invFun | ⟨v,t,w,j⟩=>⟨⟨v,t,w⟩,j⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem mass (p:A.Inc):total (pieces A Q).port (pieces A Q).deg p=∏v,(Q v).sheets:=by
  classical
  let f (v:A.Old) (j:Face A Q v):=((Q v).piece j.1.val).map.port j.2
  let weight (v:A.Old) (j:Face A Q v):=((Q v).piece j.1.val).map.degree j.2
  let s (v:A.Old):=(Q v).sheets
  let e:=unpack A Q
  let congruent (j:Labels A Q):liftedPort f s (e j)=(pieces A Q).port j:=by
    rcases j with ⟨⟨v,k,w⟩,j⟩;rfl
  let C:=restrictEquiv e (pieces A Q).port (liftedPort f s) congruent p
  rw [sum_over]
  calc _=∑j:Ends (liftedPort f s) p,weight j.val.1 j.val.2.2:=Fintype.sum_equiv C _ _ (fun _=>rfl)
       _=∑q:Fin (copies s p.1)×Ends (f p.1) p.2,weight p.1 q.2.val:=by
         apply Fintype.sum_equiv (copyFiber f s p.1 p.2)
         rintro ⟨⟨i,k,w⟩,eq⟩;obtain rfl:i=p.1:=congrArg Sigma.fst eq;rfl
       _=copies s p.1*(Q p.1).sheets:=by
         have total_ : total (f p.1) (weight p.1) p.2=(Q p.1).sheets:=(Q p.1).occupied.uniform p.2
         rw [Fintype.sum_prod_type,←total_,sum_over]
         simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
       _=_:=Nat.div_mul_cancel (Finset.dvd_prod_of_mem s (Finset.mem_univ p.1))

#print axioms pieces
#print axioms mass
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
