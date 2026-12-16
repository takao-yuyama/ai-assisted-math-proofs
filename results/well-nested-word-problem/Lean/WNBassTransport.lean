import WNBassEdgeReps
import WNBassIntegrate

namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t} {d:Domain a}
variable (f:LabelFamily (Z:=Z) d) (s:EdgeClass a→Z)

noncomputable def forwardValue (q:EdgeClass a) (g:G) :=
    twist d f g (representative d q).src*s q*(twist d f g (representative d q).dst)⁻¹

noncomputable def readEdge (e:Edge t) : Z :=
  let u := transport d e
  let h := forwardValue f s (orbitEdge a e) u.1
  if u.2 then h else h⁻¹

theorem class_of_points (q:EdgeClass a) (g:G) (b:Bool) :
    orbitEdge a (points (a:=a) g b (representative d q))=q := by
  cases b <;> simp only [points,Bool.false_eq_true,ite_false,ite_true,orbitEdge_rev,orbitEdge_move,represents]

theorem presented (d:Domain a) (e:Edge t) : ∃q:EdgeClass a,∃g:G,∃b:Bool,points (a:=a) g b (representative d q)=e :=
  ⟨_,_,_,reaches d e⟩

theorem read_points (no:NoInversion a) (free:EdgeFree a) (q:EdgeClass a) (g:G) (b:Bool) :
    readEdge f s (points (a:=a) g b (representative d q))=if b then forwardValue f s q g else (forwardValue f s q g)⁻¹ := by
  let e := points (a:=a) g b (representative d q)
  have loc : orbitEdge a e=q := class_of_points _ _ _
  have move : transport d e=(g,b) := identify d no free e g b (by rw [loc])
  change (if (transport d e).2 then forwardValue f s (orbitEdge a e) (transport d e).1 else _) = _
  rw [move,loc]

noncomputable def labels (no:NoInversion a) (free:EdgeFree a) : Labels f where
  edge := readEdge f s
  rev e := by
    obtain ⟨q,g,b,rfl⟩ := presented d e
    rw [points_rev,read_points f s no free,read_points f s no free]
    cases b <;> simp
  move h e := by
    obtain ⟨q,g,b,rfl⟩ := presented d e
    rw [points_move,read_points f s no free,read_points f s no free]
    cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,points,Edge.rev,Action.onEdge,forwardValue,twist_mul,mul_inv_rev] <;> group

theorem rep_value (no:NoInversion a) (free:EdgeFree a) (q:EdgeClass a) :
    (labels f s no free).edge (representative d q)=s q := by
  have h := read_points f s no free q 1 true
  have id : a.onEdge 1 (representative d q)=representative d q := edge_one a _
  simpa [labels,points,id,forwardValue] using h

theorem flat (no:NoInversion a) (free:EdgeFree a) (hs:∀q,Internal d q→s q=1) (e:Edge t)
    (l:home d e.src=e.src) (r:home d e.dst=e.dst) : (labels f s no free).edge e=1 := by
  obtain ⟨q,g,b,h⟩ := presented d e
  have cls : orbitEdge a e=q := h ▸ class_of_points q g b
  have internal : Internal d q := ⟨e,cls,l,r⟩
  let rep := representative d q
  have ok := in_domain d internal
  have fixed {v:V} (yes:home d v=v) (after:home d (a.act g v)=a.act g v) : a.act g v=v :=
    after.symm.trans ((home_move d g v).trans yes)
  have trivial : g=1 := by
    apply free g rep
    apply Edge.ext
    · apply fixed ok.1
      cases b with
      | true => exact (congrArg (fun x:Edge t=>home d x.src) h).trans (l.trans (congrArg Edge.src h).symm)
      | false => exact (congrArg (fun x:Edge t=>home d x.dst) h).trans (r.trans (congrArg Edge.dst h).symm)
    · apply fixed ok.2
      cases b with
      | true => exact (congrArg (fun x:Edge t=>home d x.dst) h).trans (r.trans (congrArg Edge.dst h).symm)
      | false => exact (congrArg (fun x:Edge t=>home d x.src) h).trans (l.trans (congrArg Edge.src h).symm)
  change readEdge f s e=1
  rw [←h,read_points f s no free,trivial]
  cases b <;> simp [forwardValue,hs q internal]

#print axioms labels
#print axioms flat
end WellNestedWordProblem.BassSerre
