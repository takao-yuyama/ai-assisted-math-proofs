import WellNestedWordProblem.RelativeSurfaceMaps.OpenBoundaryOrder
import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceBasepoints
namespace WellNestedWordProblem.SurfaceGraph.OpenSurface
variable {A B:Type} [Group A] [Group B]

theorem joint_left (m:Model A g (b+1)) (n:Model B h (c+1)) (k:Fin b):
    (jointModel m n).generators.boundary (Fin.castAdd c k)=Edge.lhs (leftEnd m) (leftEnd n) (m.generators.boundary k.castSucc):=by
  change Fin.append _ _ (Fin.castAdd c k)=_
  rw [Fin.append_left]
  exact sound_boundary m (Edge.lhs _ _) k.castSucc

theorem joint_right (m:Model A g (b+1)) (n:Model B h (c+1)) (k:Fin c):
    (jointModel m n).generators.boundary (Fin.natAdd b k)=Edge.rhs (leftEnd m) (leftEnd n) (n.generators.boundary k.castSucc):=by
  change Fin.append _ _ (Fin.natAdd b k)=_
  rw [Fin.append_right]
  exact sound_boundary n (Edge.rhs _ _) k.castSucc

structure Joint (m:Model A g (b+1)) (n:Model B h (c+1)) (i:Fin (b+1)) (j:Fin (c+1)) where
  chart:Model (Edge.Union (m.generators.boundary i) (n.generators.boundary j)) (g+h) (b+c)
  leftTurn:A
  rightTurn:B
  left:∀k:Fin b,chart.generators.boundary (Fin.castAdd c k)=
    Edge.lhs _ _ (leftTurn⁻¹*m.generators.boundary (i.succAbove k)*leftTurn)
  right:∀k:Fin c,chart.generators.boundary (Fin.natAdd b k)=
    Edge.rhs _ _ (rightTurn⁻¹*n.generators.boundary (j.succAbove k)*rightTurn)

/-- Glue actual specified peripheral elements in two surface groups.
The amalgam is taken on those elements themselves. Every remaining
boundary class is tracked through its original factor. -/
theorem join_at (m:Model A g (b+1)) (n:Model B h (c+1)) (i:Fin (b+1)) (j:Fin (c+1)):
    Nonempty (Joint m n i j):=by
  obtain ⟨l⟩:=mark_last m i
  obtain ⟨r⟩:=mark_last n j
  let e:Edge.Union (leftEnd l.model) (leftEnd r.model)≃*Edge.Union (m.generators.boundary i) (n.generators.boundary j):=reframe l.turn r.turn l.end_value r.end_value
  let change:=carry (jointModel l.model r.model) e
  refine ⟨⟨change,l.turn,r.turn,?_,?_⟩⟩
  · intro k
    change (carry _ e).generators.boundary _=_
    rw [carry_boundary (jointModel l.model r.model) e _,joint_left l.model r.model k]
    exact (conjugated_left l.turn r.turn l.end_value r.end_value _).trans
      (congrArg (fun x=>Edge.lhs _ _ (l.turn⁻¹*x*l.turn)) (l.remaining k))
  · intro k
    change (carry _ e).generators.boundary _=_
    rw [carry_boundary (jointModel l.model r.model) e _,joint_right l.model r.model k]
    exact (conjugated_right l.turn r.turn l.end_value r.end_value _).trans
      (congrArg (fun x=>Edge.rhs _ _ (r.turn⁻¹*x*r.turn)) (r.remaining k))
#print axioms join_at
end WellNestedWordProblem.SurfaceGraph.OpenSurface
