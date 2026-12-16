import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalHull
import WNGeometryCubicalAction

/-! The cubical halfspace hull of a quasiconvex subgroup orbit has
only finitely many vertex orbits in a locally finite wall dual. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

def orbit (H:Subgroup G) (o:V seeds) : Set (V seeds) := {v|∃h:H,translateChoice h.val o=v}
def ball (o:V seeds) (R:Nat) : Set (V seeds) := {v|(dualGraph seeds).Reachable o v ∧ (dualGraph seeds).dist o v≤R}

theorem translated_distance (g:G) {u v:V seeds} (reach:(dualGraph seeds).Reachable u v) :
    (dualGraph seeds).dist (translateChoice g u) (translateChoice g v)=(dualGraph seeds).dist u v := by
  have short (g:G) {u v:V seeds} (p:(dualGraph seeds).Reachable u v) :
      (dualGraph seeds).dist (translateChoice g u) (translateChoice g v)≤(dualGraph seeds).dist u v := by
    obtain ⟨walk,len⟩:=p.exists_walk_length_eq_dist
    exact ((dualGraph seeds).dist_le (walk.map (graphTranslate g))).trans (by rw [SimpleGraph.Walk.length_map,len])
  exact le_antisymm (short g reach) (by simpa only [translateChoice_mul,inv_mul_cancel,translateChoice_one] using short g⁻¹ (translate_reachable g reach))

private theorem shifted_ball (g:G) (o:V seeds) (R:Nat) {v:V seeds} (inside:v∈ball (translateChoice g o) R) :
    translateChoice g⁻¹ v∈ball o R := by
  have move:=translate_reachable g⁻¹ inside.1
  have d:=translated_distance g⁻¹ inside.1
  rw [translateChoice_mul,inv_mul_cancel,translateChoice_one] at move d
  exact ⟨move,d.le.trans inside.2⟩

theorem finite_hull_orbits (H:Subgroup G) (o:V seeds) (D:Nat)
    (qc:IntervalClose (orbit H o) D) (conn:∀h:H,(dualGraph seeds).Reachable o (translateChoice h.val o))
    (proper:∀R,(ball o R).Finite) :
    ∃F:Finset (V seeds),∀v:V seeds,(dualGraph seeds).Reachable o v→contains (orbit H o) v →
      ∃h:H,∃u∈F,translateChoice h.val u=v := by
  classical
  let X:=dualGraph seeds
  let Y:=orbit H o
  let B:=(proper D).toFinset
  let F:=(proper (B.card*D)).toFinset
  refine ⟨F,?_⟩
  intro v reach hull
  have oo:o∈Y:=⟨1,translateChoice_one o⟩
  have find_:∃n:Nat,∃y∈Y,X.dist v y=n:=⟨_,o,oo,rfl⟩
  obtain ⟨y,hy,eq⟩:=Nat.find_spec find_
  have min_ (z) (hz:z∈Y) : X.dist v y≤X.dist v z:=eq ▸ Nat.find_min' find_ ⟨z,hz,rfl⟩
  obtain ⟨h,rfl⟩:=hy
  let y:=translateChoice h.val o
  have yh:y∈Y:=⟨h,rfl⟩
  let b:=B.image (translateChoice h.val)
  have covers (u:V seeds) (path:X.Reachable y u) (small:X.dist y u≤D) : u∈b := by
    have back:=shifted_ball h.val o D (show u∈ball y D from ⟨path,small⟩)
    exact Finset.mem_image.mpr ⟨_,(proper D).mem_toFinset.mpr back,by rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]⟩
  have all (z) (inY:z∈Y) : X.Reachable y z:=by obtain ⟨k,rfl⟩:=inY; exact (conn h).symm.trans (conn k)
  have path: X.Reachable y v:=(conn h).symm.trans reach
  have bound:=nearest_bound Y D qc v y yh hull path all min_ b covers
  have big:X.dist y v≤B.card*D:=(X.dist_comm (u:=y) (v:=v)).le.trans (bound.trans (Nat.mul_le_mul_right D Finset.card_image_le))
  have back:=shifted_ball h.val o (B.card*D) (show v∈ball y _ from ⟨path,big⟩)
  exact ⟨h,_,(proper _).mem_toFinset.mpr back,by rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]⟩

#print axioms finite_hull_orbits
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

