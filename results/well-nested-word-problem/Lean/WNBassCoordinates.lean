import WNPlaneFreeFactors
import TreeFreeGroup

/-! Coordinates on vertices of a tree action with arbitrary vertex
stabilizers. They are normalized on a connected set of orbit
representatives; their failure to be equivariant is a stabilizer cocycle. -/
namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree
open WNPlane.FreeFactors (Fix)
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t} (d:Domain a)

theorem act_one (a:Action G V t) (v:V) : a.act 1 v=v := a.unit v
theorem act_mul (a:Action G V t) (g h:G) (v:V) : a.act (g*h) v=a.act g (a.act h v) := a.mul g h v

def home (v:V) := d.point (orbitOf a v)
@[simp] theorem home_point (q:Orbit a) : home d (d.point q)=d.point q := by simp [home,d.class_point]
@[simp] theorem home_move (g:G) (v:V) : home d (a.act g v)=home d v := by simp [home,orbit_act]

noncomputable def coord (v:V) : G := by classical exact if v=home d v then 1 else coordinate d v
@[simp] theorem coord_home (v:V) : coord d (home d v)=1 := by simp [coord,home,d.class_point]
@[simp] theorem coord_point (q:Orbit a) : coord d (d.point q)=1 := by simp [coord]
theorem locates (v:V) : a.act (coord d v) (home d v)=v := by
  classical
  unfold coord
  split
  · rename_i e; simpa [act_one] using e.symm
  · exact located d v

noncomputable def defect (g:G) (v:V) := (coord d (a.act g v))⁻¹*g*coord d v

theorem defect_fixes (g:G) (v:V) : a.act (defect d g v) (home d v)=home d v := by
  unfold defect
  rw [act_mul,locates,act_mul]
  have yes := congrArg (a.act (coord d (a.act g v))⁻¹) (locates d (a.act g v))
  rw [←act_mul,show (coord d (a.act g v))⁻¹*coord d (a.act g v)=1 from inv_mul_cancel _,act_one,home_move] at yes
  exact yes.symm

abbrev LabelFamily := ∀q:Orbit a,Fix a (d.point q)→*Z

noncomputable def valueAt (f:LabelFamily (Z:=Z) d) (q:Orbit a) (g:G) : Z := by
  classical
  exact if h:g∈Fix a (d.point q) then f q ⟨g,h⟩ else 1

noncomputable def localValue (f:LabelFamily (Z:=Z) d) (v:V) (g:G) := valueAt d f (orbitOf a v) g

@[simp] theorem local_move (f:LabelFamily (Z:=Z) d) (v:V) (g h:G) :
    localValue d f (a.act g v) h=localValue d f v h := by
  rw [localValue,orbit_act]; rfl

theorem local_mul (f:LabelFamily (Z:=Z) d) (v:V) {g h:G}
    (x:a.act g (home d v)=home d v) (y:a.act h (home d v)=home d v) :
    localValue d f v (g*h)=localValue d f v g*localValue d f v h := by
  have z : a.act (g*h) (home d v)=home d v := by rw [act_mul,y,x]
  change g∈Fix a (d.point (orbitOf a v)) at x
  change h∈Fix a (d.point (orbitOf a v)) at y
  change g*h∈Fix a (d.point (orbitOf a v)) at z
  simp only [localValue,valueAt,dif_pos x,dif_pos y,dif_pos z]
  exact (f (orbitOf a v)).map_mul ⟨g,x⟩ ⟨h,y⟩

@[simp] theorem local_one (f:LabelFamily (Z:=Z) d) (v:V) : localValue d f v 1=1 := by
  rw [localValue,valueAt,dif_pos (Subgroup.one_mem _)]
  exact (f _).map_one

theorem local_point (f:LabelFamily (Z:=Z) d) (q:Orbit a) (x:Fix a (d.point q)) :
    localValue d f (d.point q) x=f q x := by
  rw [localValue,d.class_point,valueAt,dif_pos x.property]

noncomputable def twist (f:LabelFamily (Z:=Z) d) (g:G) (v:V) := localValue d f v (defect d g v)

@[simp] theorem twist_one (f:LabelFamily (Z:=Z) d) (v:V) : twist d f 1 v=1 := by simp [twist,defect,act_one]

theorem twist_mul (f:LabelFamily (Z:=Z) d) (g h:G) (v:V) :
    twist d f (g*h) v=twist d f g (a.act h v)*twist d f h v := by
  have e : defect d (g*h) v=defect d g (a.act h v)*defect d h v := by simp [defect,act_mul,mul_assoc]
  unfold twist
  rw [e,local_mul d f _ (by simpa only [home_move] using defect_fixes d g (a.act h v)) (defect_fixes d h v),local_move]

#print axioms twist_mul
end WellNestedWordProblem.BassSerre
