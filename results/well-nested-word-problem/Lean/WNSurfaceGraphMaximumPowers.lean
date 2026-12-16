import WNGraphPairRealization
import WNSurfaceGraphTargetLoops
import WNSurfaceGraphWhiteheadLabels
import WNSurfaceGraphSheetDegrees
namespace WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier Function
variable {I E H:Type} [Fintype I] [Fintype E] [Group H] {w:Multiword I E}
variable (M:Realization w)
noncomputable abbrev diagram := (system w).cornerDiagram M.gluing
abbrev Points := (system w).Corner M.count×Bool
noncomputable abbrev upper := step (diagram M)
abbrev Faces := Cycles (upper M)
def down (q:Points M) : Tag w×Bool := (q.1.1,q.2)
def port (q:Tag w×Bool) : I×Bool := (q.1.1,q.2)
noncomputable def facePort (c:Faces M) := port (down M (base (upper M) c))
noncomputable def multiplicity (c:Faces M) := clock (upper M) c / (w (facePort M c).1).length

theorem overstep (q:Points M) : down M (upper M q)=rowsStep (cyclicNext w) (down M q) := by
  obtain ⟨q,b⟩:=q; cases b <;> rfl

theorem degree_spec (c:Faces M) : 0 < multiplicity M c ∧ clock (upper M) c=multiplicity M c*(w (facePort M c).1).length := by
  let z:=base (upper M) c
  let t:=down M z
  obtain ⟨k,pos,num,_⟩:=period_descent (upper M) (rowsStep (cyclicNext w)) (down M) (overstep M) (fun _=>(1:PUnit)) c
  have target:(minimalPeriod (rowsStep (cyclicNext w)) t)=(w t.1.1).length := target_period w t.1.1 t.2 t.1.2
  have eq:clock (upper M) c=k*(w (facePort M c).1).length := num.trans (congrArg (k*·) target)
  have good:0<(w (facePort M c).1).length:=t.1.2.pos
  have actual:multiplicity M c=k := by rw [multiplicity,eq,Nat.mul_div_cancel _ good]
  exact ⟨actual ▸ pos,actual ▸ eq⟩

theorem projected_value (f:E→H) (c:Faces M) :
    let t:=facePort M c
    Conjugate (read (upper M) (fun p=>lit f (targetLabel w (down M p))) (base (upper M) c) (clock (upper M) c))
      ((signed t.2 (value f (w t.1)))^multiplicity M c) := by
  let t:=down M (base (upper M) c)
  let a (q:Tag w×Bool) := lit f (targetLabel w q)
  obtain ⟨k,_,num,h⟩:=period_descent (upper M) (rowsStep (cyclicNext w)) (down M) (overstep M) a c
  have pp:minimalPeriod (rowsStep (cyclicNext w)) t=(w t.1.1).length:=target_period w t.1.1 t.2 t.1.2
  have num':clock (upper M) c=k*(w t.1.1).length:=num.trans (congrArg (k*·) pp)
  have kEq:k=multiplicity M c:=Nat.eq_of_mul_eq_mul_right t.1.2.pos (num'.symm.trans (degree_spec M c).2)
  change Conjugate (read (upper M) (a∘down M) _ _) _
  rw [h]
  change Conjugate (read _ a t _^k) _
  rw [pp,kEq]
  obtain ⟨s,eq⟩:=target_read w f t.1.1 t.2 t.1.2
  refine ⟨s,?_⟩
  have conjugate:=map_pow (MulAut.conj s) (signed t.2 (value f (w t.1.1))) (multiplicity M c)
  exact (congrArg (·^multiplicity M c) eq).trans conjugate.symm

/-- The actual signed boundary of the upstairs surface maps to a
conjugate of the designated downstairs boundary to its covering degree,
with the sign of the chosen orientation. -/
theorem perimeter (o:OrientedLinks (diagram M)) (f:E→H) (c:Faces M) :
    let t:=facePort M c
    Conjugate (value (fun v:(system w).Edge M.count×Bool=>f v.1.1) (boundaries (diagram M) o c))
      ((signed t.2 (value f (w t.1)))^multiplicity M c) := by
  let mark (v:(system w).Edge M.count×Bool):=f v.1.1
  let a (q:Tag w×Bool) := lit f (targetLabel w q)
  have labels (p:Points M) : lit mark (crossing (diagram M) o p)=a (down M p) := by
    have h := (system w).crossing_label M.gluing o p
    exact congrArg (lit f) h
  change Conjugate (value mark (rows (upper M) (crossing (diagram M) o) c)) _
  rw [read_orbit,funext labels]
  exact projected_value M f c

#print axioms perimeter
end WellNestedWordProblem.GraphPair.Whitehead.Maximum
