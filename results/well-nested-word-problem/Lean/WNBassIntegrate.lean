import WNBassCoordinates

namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t}
variable {d:Domain a} (f:LabelFamily (Z:=Z) d)

structure Labels where
  edge : Edge t→Z
  rev : ∀e,edge e.rev=(edge e)⁻¹
  move : ∀g e,edge (a.onEdge g e)=twist d f g e.src*edge e*(twist d f g e.dst)⁻¹

variable {f} (L:Labels f)
noncomputable def pot (v:V) := potential L.edge v
noncomputable def across (g:G) (v:V) := pot L (a.act g v)*twist d f g v*(pot L v)⁻¹

theorem pot_edge (e:Edge t) : pot L e.dst=pot L e.src*L.edge e := potential_edge L.edge L.rev e

theorem adjacent (g:G) (e:Edge t) : across L g e.dst=across L g e.src := by
  have h := pot_edge L (a.onEdge g e)
  change pot L (a.act g e.dst)=pot L (a.act g e.src)*L.edge (a.onEdge g e) at h
  simp only [across,h,pot_edge L e,L.move,mul_inv_rev]
  group

theorem constant (g:G) (v:V) : across L g v=across L g t.root := by
  by_cases h:v=t.root
  · rw [h]
  · let e:Edge t := ⟨t.parent v,v,Or.inr ⟨h,rfl⟩⟩
    exact (adjacent L g e).trans (constant g (t.parent v))
termination_by t.height v
decreasing_by have := t.lower v h; omega

noncomputable def develop : G→*Z where
  toFun g := across L g t.root
  map_one' := by simp [across,act_one]
  map_mul' g h := by
    rw [←constant L g (a.act h t.root)]
    simp only [across,act_mul,twist_mul]
    group

theorem computes (g:G) (v:V) : develop L g=pot L (a.act g v)*twist d f g v*(pot L v)⁻¹ :=
  (constant L g v).symm

#print axioms develop
end WellNestedWordProblem.BassSerre
