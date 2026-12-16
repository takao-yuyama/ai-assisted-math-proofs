import WNPlaneAxisNormalization
import WNPlaneCyclicIndex
import WNPlaneDistinctDirections
import WNGeometryItineraries

/-! A virtually cyclic commensurator supplies the finite right-coset
representatives in the signed relative presentation. -/
namespace WNPlane.Axes
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Itineraries
open MullerSchupp.ParentCosets (InfiniteOrder E)
open ShortCoset (commensuratorSubgroup)
attribute [local instance] WNPlane.projectInstance
variable {G J : Type} [Group G]

private theorem coordinate (a : G) (z : ℤ) : MullerSchupp.CyclicWeightCoordinates.zpow a z=a^z := by
  cases z with
  | ofNat n => exact (natPow_project _ _).trans (zpow_natCast _ _).symm
  | negSucc n => change MullerSchupp.ParentCosets.pow a⁻¹ (n+1)=_; simp [natPow_project,zpow_negSucc,inv_pow]

theorem finite_spelling (H : Subgroup G) [Group.IsVirtuallyCyclic H] (g : G)
    (member : g∈H) (inf : InfiniteOrder g) :
    ∃rs : List G,(∀r∈rs,r∈H) ∧ ∀x∈H,∃r∈rs,∃z:ℤ,x=g^z*r := by
  let axis : H := ⟨g,member⟩
  have nonperiodic : ¬IsOfFinOrder axis := by
    intro fin
    obtain ⟨n,hn,unit⟩ := fin.exists_pow_eq_one
    exact inf n hn ((natPow_project _ _).trans (congrArg Subtype.val unit))
  let _ := finite_index_of_infinite_axis axis nonperiodic
  obtain ⟨rs,all⟩ := right_reps (Subgroup.zpowers axis)
  refine ⟨rs.map Subtype.val,?_,?_⟩
  · intro r hr; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr; exact y.property
  · intro x hx
    obtain ⟨r,hr,z,eq⟩ := all ⟨x,hx⟩
    refine ⟨r.val,List.mem_map.mpr ⟨_,hr,rfl⟩,z,?_⟩
    have e : g^z=x*r.val⁻¹ := congrArg Subtype.val eq
    rw [e,inv_mul_cancel_right]

theorem presentation (rho : J→G) (diff : Distinct rho) (rigid : Rigid rho) (live : ∀j,InfiniteOrder (rho j))
    (vc : ∀j,Group.IsVirtuallyCyclic (commensuratorSubgroup (rho j)))
    (ordinary : List G) (symm : ∀g∈ordinary,g⁻¹∈ordinary) (tags : List J) (all : ∀j,j∈tags) :
    ∃P : Presentation (frame rho diff),P.ordinary=ordinary ∧ P.tags=tags ∧ SoundReps _ P := by
  classical
  let A := frame rho diff
  let H (j : J) := commensuratorSubgroup (rho j)
  let g (j : J) := A.gen (A.base j)
  have equiv (j : J) (x : G) : Peripheral A j x↔x∈H j := peripheral rho diff rigid j x
  have member (j : J) : g j∈H j := by
    have signed := (pair_iff _ _).mp (show pair (g j)=pair (rho j) by simpa [A,g,frame,point] using chosen (point rho j 1))
    have own : rho j ∈ H j := by
      change MullerSchupp.ParentCosets.Related (rho j) (push (rho j) (rho j))
      rw [show push (rho j) (rho j)=rho j by simp [push,MulAut.conj_apply,mul_assoc]]
      exact MullerSchupp.ParentCosets.related_refl _
    exact signed.elim (fun e => e ▸ own) (fun e => e ▸ (H j).inv_mem own)
  have stuff (j : J) := @finite_spelling G _ (H j) (vc j) (g j) (member j) (infinite_gen rho live _)
  choose rs inside cover using stuff
  let P : Presentation A := {
    ordinary := ordinary
    symmetric := symm
    tags := tags
    allTags := all
    reps := rs
    subgroup := fun j => ⟨(equiv _ _).mpr (H j).one_mem,fun h k => (equiv _ _).mpr ((H j).mul_mem ((equiv _ _).mp h) ((equiv _ _).mp k)),fun h => (equiv _ _).mpr ((H j).inv_mem ((equiv _ _).mp h))⟩
    spell := by
      intro j x hx
      obtain ⟨r,hr,z,eq⟩ := cover j x ((equiv _ _).mp hx)
      cases z with
      | ofNat n =>
        refine ⟨false,r,hr,n,?_⟩
        change x=MullerSchupp.CyclicWeightCoordinates.zpow (g j) (sign false n)*r
        simpa [sign,coordinate] using eq
      | negSucc n =>
        refine ⟨true,r,hr,n+1,?_⟩
        change x=MullerSchupp.CyclicWeightCoordinates.zpow (g j) (sign true ((n+1:ℕ):ℤ))*r
        have e : sign true ((n+1:ℕ):ℤ)=Int.negSucc n := by simp [sign]; omega
        rw [coordinate,e]; exact eq }
  refine ⟨P,rfl,rfl,?_⟩
  intro j f r hr n
  apply (equiv _ _).mpr
  change MullerSchupp.CyclicWeightCoordinates.zpow (g j) _ * r ∈ H j
  rw [coordinate]
  exact (H j).mul_mem ((H j).zpow_mem (member j) _) (inside _ _ hr)

#print axioms presentation
end WNPlane.Axes
