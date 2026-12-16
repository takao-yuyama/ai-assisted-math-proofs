import WNBassCoordinates

namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)

abbrev EdgeClass (a:Action G V t) := Quotient (edgeOrbit a)
def orbitEdge (a:Action G V t) (e:Edge t) : EdgeClass a := Quotient.mk _ e

theorem orbitEdge_move (g:G) (e:Edge t) : orbitEdge a (a.onEdge g e)=orbitEdge a e :=
  (Quotient.sound (show (edgeOrbit a).r e (a.onEdge g e) from ⟨g,Or.inl rfl⟩)).symm

theorem orbitEdge_rev (e:Edge t) : orbitEdge a e.rev=orbitEdge a e :=
  (Quotient.sound (show (edgeOrbit a).r e e.rev from ⟨1,Or.inr (by rw [show a.onEdge 1 e=e from edge_one a e])⟩)).symm

def Internal (q:EdgeClass a) : Prop :=
  ∃e:Edge t,orbitEdge a e=q ∧ home d e.src=e.src ∧ home d e.dst=e.dst

noncomputable def representative (q:EdgeClass a) : Edge t := by
  classical exact if h:Internal d q then h.choose else q.out

theorem represents (q:EdgeClass a) : orbitEdge a (representative d q)=q := by
  classical
  unfold representative
  split
  · rename_i h; exact h.choose_spec.1
  · exact Quotient.out_eq _

theorem in_domain {q:EdgeClass a} (h:Internal d q) :
    home d (representative d q).src=(representative d q).src ∧
    home d (representative d q).dst=(representative d q).dst := by
  rw [representative,dif_pos h]
  exact h.choose_spec.2

def EdgeFree (a:Action G V t) : Prop := ∀ (g:G) (e:Edge t), a.onEdge g e = e → g = 1

theorem edge_inj (f:EdgeFree a) (e:Edge t) {g h:G} (eq:a.onEdge g e=a.onEdge h e) : g=h := by
  have b := congrArg (a.onEdge h⁻¹) eq
  have mul (x y:G) (z:Edge t) : a.onEdge (x*y) z = a.onEdge x (a.onEdge y z) := edge_mul a x y z
  rw [←mul,←mul,inv_mul_cancel,show a.onEdge 1 e=e from edge_one a e] at b
  exact eq_of_inv_mul_eq_one (f _ _ b) |>.symm

/-- The group transporter and whether an edge must be reversed are
uniquely determined relative to a fixed orbit representative. -/
def points (g:G) (forward:Bool) (r:Edge t) := if forward then a.onEdge g r else (a.onEdge g r).rev

theorem points_move (g h:G) (b:Bool) (e:Edge t) : a.onEdge g (points (a:=a) h b e)=points (a:=a) (g*h) b e := by
  have m : a.onEdge (g*h) e=a.onEdge g (a.onEdge h e) := edge_mul a .. 
  cases b <;> simp [points,m]

theorem points_rev (g:G) (b:Bool) (e:Edge t) : (points (a:=a) g b e).rev=points (a:=a) g (!b) e := by cases b <;> rfl

theorem unique_points (no:NoInversion a) (free:EdgeFree a) (r:Edge t) (g h:G) (b c:Bool)
    (eq:points (a:=a) g b r=points (a:=a) h c r) : g=h ∧ b=c := by
  cases b <;> cases c
  · exact ⟨edge_inj free _ (congrArg Edge.rev eq),rfl⟩
  · exact (opposite_impossible a no h g r eq.symm).elim
  · exact (opposite_impossible a no g h r eq).elim
  · exact ⟨edge_inj free _ eq,rfl⟩

theorem has_transport (e:Edge t) :
    ∃v:G×Bool,points (a:=a) v.1 v.2 (representative d (orbitEdge a e))=e := by
  obtain ⟨g,h|h⟩ := Quotient.exact (represents d (orbitEdge a e))
  · exact ⟨(g,true),h⟩
  · exact ⟨(g,false),h⟩

noncomputable def transport (e:Edge t) := (has_transport d e).choose
theorem reaches (e:Edge t) : points (a:=a) (transport d e).1 (transport d e).2 (representative d (orbitEdge a e))=e :=
  (has_transport d e).choose_spec

theorem identify (no:NoInversion a) (free:EdgeFree a) (e:Edge t) (g:G) (b:Bool)
    (eq:points (a:=a) g b (representative d (orbitEdge a e))=e) : transport d e=(g,b) := by
  obtain ⟨x,y⟩ := unique_points no free _ _ _ _ _ ((reaches d e).trans eq.symm)
  exact Prod.ext x y

#print axioms identify
end WellNestedWordProblem.BassSerre
