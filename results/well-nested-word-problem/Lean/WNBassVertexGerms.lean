import WNBassVertexMultiwords
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a)
def tag : Ports d o→EdgeClass a×Bool
  | .inl q=>(q.val,true)
  | .inr q=>(q.val,false)
theorem tag_injective : Function.Injective (tag d o) := by
  rintro (⟨q,h⟩|⟨q,h⟩) (⟨r,k⟩|⟨r,k⟩) eq <;> simp_all [tag]
noncomputable def oriented (i:Ports d o) : Edge t:=
  let e:=representative d (tag d o i).1
  if (tag d o i).2 then e else e.rev
noncomputable def germ (i:Ports d o) : Edge t:=
  a.onEdge ((coord d (oriented d o i).src)⁻¹) (oriented d o i)
theorem origin (i:Ports d o) : orbitOf a (oriented d o i).src=o:=by
  rcases i with ⟨q,h⟩|⟨q,h⟩ <;> exact h
theorem starts (i:Ports d o) : (germ d o i).src=d.point o := by
  let u:=(oriented d o i).src
  have location:=congrArg (a.act (coord d u)⁻¹) (locates d u)
  rw [←act_mul,inv_mul_cancel,act_one] at location
  exact location.symm.trans (congrArg d.point (origin d o i))
theorem germ_as_points (i:Ports d o) : germ d o i=points (a:=a) (coord d (oriented d o i).src)⁻¹ (tag d o i).2 (representative d (tag d o i).1) := by
  rcases i with ⟨q,h⟩|⟨q,h⟩ <;> rfl

theorem different_bits (no:NoInversion a) (e:Edge t) (g h:G) (b c:Bool)
    (eq:points (a:=a) g b e=points (a:=a) h c e) : b=c:=by
  cases b <;> cases c
  · rfl
  · exact (opposite_impossible a no h g e eq.symm).elim
  · exact (opposite_impossible a no g h e eq).elim
  · rfl

theorem different_germs (no:NoInversion a) {i j:Ports d o} (x:Fix a (d.point o))
    (hit:a.act x (germ d o i).dst=(germ d o j).dst) : i=j := by
  have fixed:a.act x (d.point o)=d.point o:=x.property
  have edges:a.onEdge x (germ d o i)=germ d o j:=Edge.ext (by change a.act x _=_; rw [starts,starts,fixed]) hit
  rw [germ_as_points,germ_as_points,points_move] at edges
  have cls:(tag d o i).1=(tag d o j).1:=(class_of_points ..).symm.trans ((congrArg (orbitEdge a) edges).trans (class_of_points ..))
  rw [cls] at edges
  exact tag_injective d o (Prod.ext cls (different_bits no _ _ _ _ _ edges))

#print axioms different_germs
end WellNestedWordProblem.BassSerre.CyclicVertex
