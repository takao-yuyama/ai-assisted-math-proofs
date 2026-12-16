import WNBassCyclicTransport
import WNBassGeneration
namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t} (d:Domain a)

noncomputable def toHome (v:V) : Fix a v→*Fix a (d.point (orbitOf a v)) where
  toFun h:=⟨(coord d v)⁻¹*(h:G)*coord d v,by
    have p:=defect_fixes d (h:G) v
    have fix:a.act h v=v:=h.property
    change a.act _ (home d v)=home d v
    simpa only [defect,fix] using p⟩
  map_one':=Subtype.ext (by simp)
  map_mul' x y:=Subtype.ext (by simp; group)

abbrev Rim (e:Edge t) := Fix a e.src ⊓ Fix a e.dst
noncomputable def leftRim (e:Edge t) : Rim (a:=a) e→*Fix a (d.point (orbitOf a e.src)) :=
  (toHome d e.src).comp (Subgroup.inclusion inf_le_left)
noncomputable def rightRim (e:Edge t) : Rim (a:=a) e→*Fix a (d.point (orbitOf a e.dst)) :=
  (toHome d e.dst).comp (Subgroup.inclusion inf_le_right)
theorem port_conjugate (e:Edge t) (h:Rim (a:=a) e) :
    (leftRim d e h:G)=stepValue d e*(rightRim d e h:G)*(stepValue d e)⁻¹ := by
  change (coord d e.src)⁻¹*(h:G)*coord d e.src=_*((coord d e.dst)⁻¹*(h:G)*coord d e.dst)*_
  unfold stepValue; group

variable {d} (f:LabelFamily (Z:=Z) d)
theorem twist_on_fix (v:V) (h:Fix a v) : twist d f h v=f (orbitOf a v) (toHome d v h) := by
  have fix:a.act h v=v:=h.property
  have p:defect d (h:G) v∈Fix a (d.point (orbitOf a v)):=defect_fixes d _ _
  rw [twist,localValue,valueAt,dite_eq_left p]
  congr 1
  apply Subtype.ext
  change (coord d (a.act h v))⁻¹*(h:G)*coord d v=(coord d v)⁻¹*(h:G)*coord d v
  rw [fix]

variable (s:EdgeClass a→Z) (z:∀q,Rim (a:=a) (representative d q))
variable (span:∀q (v:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=v)
include span in
theorem cyclic_agreement
    (edge:∀q,let e:=representative d q; f _ (leftRim d e (z q))=s q*f _ (rightRim d e (z q))*(s q)⁻¹) :
    Agreement f s := by
  intro q g hg
  let e:=representative d q
  let x:Rim (a:=a) e:=⟨g,congrArg Edge.src hg,congrArg Edge.dst hg⟩
  obtain ⟨n,power⟩:=span q x
  let l: Rim (a:=a) e→*Z:=(f _).comp (leftRim d e)
  let r: Rim (a:=a) e→*Z:=(MulAut.conj (s q)).toMonoidHom.comp ((f _).comp (rightRim d e))
  have start:l (z q)=r (z q):=edge q
  have eq:l x=r x:=by rw [←power,map_zpow,map_zpow,start]
  have first:=twist_on_fix f e.src ((Subgroup.inclusion inf_le_left) x)
  have second:=twist_on_fix f e.dst ((Subgroup.inclusion inf_le_right) x)
  change f _ (leftRim d e x)=s q*f _ (rightRim d e x)*(s q)⁻¹ at eq
  change twist d f g e.src*s q*(twist d f g e.dst)⁻¹=_
  change twist d f g e.src=f _ (leftRim d e x) at first
  change twist d f g e.dst=f _ (rightRim d e x) at second
  rw [first,second]
  change f _ (leftRim d e x)*s q*(f _ (rightRim d e x))⁻¹=_
  rw [eq]; group

#print axioms cyclic_agreement
end WellNestedWordProblem.BassSerre
