import WNSurfaceGraphMidpointCoordinates
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E H U:Type} {X:I→Type} [Group H] {t:Rooted U}
variable (D:Datum X E) (ls:List E) (all:∀e,e∈ls) (d:Full D H) (a:Action H U t) (loc:I⊕E→U)

def localRim : {i:I}→{z:I⊕E}→Half D (.inl i) z→FreeGroup (X i)
  | _,_,.enter e=>rimAt D (Arrow.front e)
  | _,_,.return_ e=>rimAt D (Arrow.rear e)

theorem liftRim {i:I} {z:I⊕E} (h:Half D (.inl i) z) :
    FreeGroup.lift ((names D ls all).vertex i) (localRim D h)=rim D ls all h := by
  cases h with
  | enter e=>exact local_rim D ls all (Arrow.front e)
  | return_ e=>exact local_rim D ls all (Arrow.rear e)

theorem cancel_act (q:H) {x y:U} (eq:a.act q x=a.act q y) : x=y := by
  simpa only [←act_mul,inv_mul_cancel,act_one] using congrArg (a.act q⁻¹) eq

theorem raw_stars (i:I) (test:∀(u w:Socket D (.inl i)) (x:FreeGroup (X i)),
    a.act (FreeGroup.lift (d.vertex i) x) (rawNeighbor D d a loc u)=rawNeighbor D d a loc w →
      u=w ∧ x∈Subgroup.zpowers (localRim D w.snd)) :
    AtStars D ls all a (basedHom D ls all d) (siteAt D d a loc) (.inl i) := by
  intro u w k eq
  obtain ⟨x,h⟩:=k.property
  change FreeGroup.lift _ x=k.val at h
  rw [←h,framed_vertex,framed_neighbor,framed_neighbor] at eq
  have raw:a.act (frame D d (.inl i)) (a.act (FreeGroup.lift (d.vertex i) x) (rawNeighbor D d a loc u))=
      a.act (frame D d (.inl i)) (rawNeighbor D d a loc w) := by
    simpa only [←act_mul,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using eq
  obtain ⟨one,n,hn⟩:=test u w x (cancel_act a _ raw)
  exact ⟨one,n,by rw [←h,←hn,map_zpow,liftRim]⟩

theorem raw_fixed (i:I) (fixes:∀x:FreeGroup (X i),a.act (FreeGroup.lift (d.vertex i) x) (loc (.inl i))=loc (.inl i))
    (k:(diagram D ls all).localGroup i) :
    a.act (basedHom D ls all d k.val) (siteAt D d a loc (.inl i))=siteAt D d a loc (.inl i) := by
  obtain ⟨x,h⟩:=k.property
  change FreeGroup.lift _ x=k.val at h
  rw [←h,framed_vertex]
  simpa only [siteAt,←act_mul,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using congrArg (a.act (frame D d (.inl i))) (fixes x)

theorem raw_adj {u v:I⊕E} (h:Half D u v)
    (edge:t.Adj (loc u) (a.act (rawJump D d h) (loc v))) :
    t.Adj (siteAt D d a loc u) (a.act (basedHom D ls all d ((graph D ls all).jump h)) (siteAt D d a loc v)) := by
  simpa only [siteAt,framed_jump,←act_mul,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using a.edge (frame D d u) edge

#print axioms raw_stars
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
