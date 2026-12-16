import WNSurfaceGraphMidpointTest
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E H U:Type} {X:I→Type} [Group H] {t:Rooted U}
variable (D:Datum X E) (f:∀i,X i→H) (r L R:E→H)
variable (leftWord:∀e,value (f (D.src e)) (D.front e)=L e*r e*(L e)⁻¹)
variable (rightWord:∀e,value (f (D.dst e)) (D.back e)=R e*(r e)⁻¹*(R e)⁻¹)

def joined : Full D H where
  vertex:=f
  seam e:=L e*(R e)⁻¹
  gluing e:=by rw [leftWord,rightWord]; group
  trivial _ h:=h.elim
variable (a:Action H U t) (site:I→U) (mid:E→U)
def chartSite := Sum.elim site (fun e=>a.act (L e) (mid e))

def neighborAt : {i:I}→{v:I⊕E}→Half D (.inl i) v→U
  | _,_,.enter e=>a.act (L e) (mid e)
  | _,_,.return_ e=>a.act (R e) (mid e)

theorem neighbor_eq (i:I) (q:Socket D (.inl i)) :
    rawNeighbor D (joined D f r L R leftWord rightWord) a (chartSite L a site mid) q=neighborAt D L R a mid q.snd := by
  rcases q with ⟨v,q⟩; cases q with
  | enter e=>simp [rawNeighbor,rawJump,neighborAt,chartSite,act_one]
  | return_ e=>simp [rawNeighbor,rawJump,neighborAt,chartSite,joined,←act_mul,mul_assoc]

include leftWord in
theorem fixed_rim (e:E) (hr:a.act (r e) (mid e)=mid e) :
    a.act (value (f (D.src e)) (D.front e)) (chartSite L a site mid (.inr e))=chartSite L a site mid (.inr e) := by
  rw [leftWord]
  simpa only [chartSite,Sum.elim_inr,←act_mul,mul_assoc,inv_mul_cancel,mul_one] using congrArg (a.act (L e)) hr

theorem left_neighbor (e:E) (adj:t.Adj (a.act (L e)⁻¹ (site (D.src e))) (mid e)) :
    t.Adj (site (D.src e)) (a.act (L e) (mid e)) := by
  simpa only [←act_mul,mul_inv_cancel,act_one] using a.edge (L e) adj

theorem right_neighbor (e:E) (adj:t.Adj (mid e) (a.act (R e)⁻¹ (site (D.dst e)))) :
    t.Adj (a.act (L e) (mid e)) (a.act (L e*(R e)⁻¹) (site (D.dst e))) := by
  simpa only [←act_mul] using a.edge (L e) adj

theorem distinct_neighbors (e:E)
    (different:a.act (L e)⁻¹ (site (D.src e))≠a.act (R e)⁻¹ (site (D.dst e))) :
    site (D.src e)≠a.act (L e*(R e)⁻¹) (site (D.dst e)) := by
  intro eq; apply different
  simpa only [←act_mul,inv_mul_cancel_left] using congrArg (a.act (L e)⁻¹) eq

#print axioms neighbor_eq
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
