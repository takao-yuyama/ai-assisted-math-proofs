import WNBassTransport
namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t} {d:Domain a}
variable (f:LabelFamily (Z:=Z) d) (s:EdgeClass a→Z)

def Agreement : Prop:=∀q g,a.onEdge g (representative d q)=representative d q → forwardValue f s q g=s q

theorem forward_mul (q:EdgeClass a) (h g:G) :
    forwardValue f s q (h*g)=twist d f h (a.act g (representative d q).src)*forwardValue f s q g*
      (twist d f h (a.act g (representative d q).dst))⁻¹ := by
  simp only [forwardValue,twist_mul,mul_inv_rev]; group

theorem forward_same (ok:Agreement f s) (q:EdgeClass a) {g h:G}
    (eq:a.onEdge g (representative d q)=a.onEdge h (representative d q)) : forwardValue f s q g=forwardValue f s q h := by
  let k:=h⁻¹*g
  let r:=representative d q
  have fixes:a.onEdge k r=r:=by
    change a.onEdge (h⁻¹*g) r=r
    have prod (x y:G) : a.onEdge (x*y) r=a.onEdge x (a.onEdge y r):=edge_mul a ..
    rw [prod,eq,←prod,inv_mul_cancel,show a.onEdge 1 r=r from edge_one a r]
  have left:a.act k r.src=r.src:=congrArg Edge.src fixes
  have right:a.act k r.dst=r.dst:=congrArg Edge.dst fixes
  have ident:h*k=g:=mul_inv_cancel_left _ _
  rw [←ident,forward_mul,ok q k fixes,left,right]
  rfl

theorem moved_value (no:NoInversion a) (ok:Agreement f s) (q:EdgeClass a) (g:G) (b:Bool) :
    readEdge f s (points (a:=a) g b (representative d q))=if b then forwardValue f s q g else (forwardValue f s q g)⁻¹ := by
  let r:=representative d q
  let e:=points (a:=a) g b r
  have loc:orbitEdge a e=q:=class_of_points _ _ _
  obtain ⟨h,c,hc⟩:∃h c,transport d e=(h,c):=⟨_,_,Prod.eta _ |>.symm⟩
  have path:=reaches d e
  rw [loc,hc] at path
  change points (a:=a) h c r=points (a:=a) g b r at path
  change (if (transport d e).2 then forwardValue f s (orbitEdge a e) (transport d e).1 else _) = _
  rw [hc,loc]
  cases c <;> cases b
  · exact congrArg Inv.inv (forward_same f s ok q (congrArg Edge.rev path))
  · exact (opposite_impossible a no g h r path.symm).elim
  · exact (opposite_impossible a no h g r path).elim
  · exact forward_same f s ok q path

noncomputable def agreedLabels (no:NoInversion a) (ok:Agreement f s) : Labels f where
  edge:=readEdge f s
  rev e:=by
    obtain ⟨q,g,b,rfl⟩:=presented d e
    rw [points_rev,moved_value f s no ok,moved_value f s no ok]; cases b <;> simp
  move h e:=by
    obtain ⟨q,g,b,rfl⟩:=presented d e
    rw [points_move,moved_value f s no ok,moved_value f s no ok,forward_mul]
    cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,points,Edge.rev,Action.onEdge,mul_inv_rev,inv_inv] <;> try group

#print axioms agreedLabels
end WellNestedWordProblem.BassSerre
