import WellNestedWordProblem.MalnormalSpecialQuotients.ThickIntervals

/-! The cubical halfspace hull of any fixed neighbourhood of a
quasiconvex subgroup orbit still has finitely many vertex orbits.
The estimate is taken before paths in the hull are chosen. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

theorem ball_add {x y z:V seeds} {R S:Nat} (h:y∈ball x R) (k:z∈ball y S):z∈ball x (R+S):=by
  exact ⟨h.1.trans k.1,(h.1.dist_triangle_left z).trans (Nat.add_le_add h.2 k.2)⟩

theorem ball_back (g:G) (o:V seeds) (R:Nat) {v:V seeds} (inside:v∈ball (translateChoice g o) R):
    translateChoice g⁻¹ v∈ball o R:=by
  have move:=translate_reachable g⁻¹ inside.1
  have d:=translated_distance g⁻¹ inside.1
  rw [translateChoice_mul,inv_mul_cancel,translateChoice_one] at move d
  exact ⟨move,d.le.trans inside.2⟩

def chunk (H:Subgroup G) (o:V seeds) (R:Nat):=thick (orbit H o) R

theorem bounded_thick_hull (H:Subgroup G) (o:V seeds) (R D:Nat) (qc:IntervalClose (orbit H o) D)
    (conn:∀h:H,(dualGraph seeds).Reachable o (translateChoice h.val o)) (proper:∀r,(ball o r).Finite):
    ∃B:Nat,∀v,(dualGraph seeds).Reachable o v→contains (chunk H o R) v→v∈chunk H o B:=by
  classical
  let X:=dualGraph seeds
  let Y:=chunk H o R
  let k:=D+2*R
  let near:=thick_interval (orbit H o) D R qc
  let F:=(proper (R+k)).toFinset
  refine ⟨R+F.card*k,?_⟩
  intro v reach hull
  have oo:o∈Y:=into_thick (orbit H o) R ⟨1,translateChoice_one o⟩
  have ex:∃n:Nat,∃y∈Y,X.dist v y=n:=⟨_,o,oo,rfl⟩
  obtain ⟨y,hy,e⟩:=Nat.find_spec ex
  have min_ (z) (hz:z∈Y):X.dist v y≤X.dist v z:=e ▸ Nat.find_min' ex ⟨z,hz,rfl⟩
  obtain ⟨p,⟨h,rfl⟩,inBall⟩:=hy
  let p:=translateChoice h.val o
  have yh:y∈Y:=⟨p,⟨h,rfl⟩,inBall⟩
  have all (z) (hz:z∈Y):X.Reachable o z:=by
    obtain ⟨_,⟨w,rfl⟩,k⟩:=hz
    exact (conn w).trans k.1
  let B:=F.image (translateChoice h.val)
  have cover (u) (walk:X.Reachable y u) (len:X.dist y u≤k):u∈B:=by
    have in_:u∈ball p (R+k):=ball_add inBall ⟨walk,len⟩
    have back:=ball_back h.val o (R+k) in_
    exact Finset.mem_image.mpr ⟨_,(proper _).mem_toFinset.mpr back,by rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]⟩
  have reached: X.Reachable y v:=(all y yh).symm.trans reach
  have bound:=nearest_bound Y k near v y yh hull reached (fun z hz=>(all y yh).symm.trans (all z hz)) min_ B cover
  have b:X.dist y v≤F.card*k:=(X.dist_comm (u:=y) (v:=v)).le.trans (bound.trans (Nat.mul_le_mul_right k Finset.card_image_le))
  exact ⟨p,⟨h,rfl⟩,ball_add inBall ⟨reached,b⟩⟩

theorem thick_hull_orbits (H:Subgroup G) (o:V seeds) (R D:Nat) (qc:IntervalClose (orbit H o) D)
    (conn:∀h:H,(dualGraph seeds).Reachable o (translateChoice h.val o)) (proper:∀r,(ball o r).Finite):
    ∃F:Finset (V seeds),∀v,(dualGraph seeds).Reachable o v→contains (chunk H o R) v→∃h:H,∃u∈F,translateChoice h.val u=v:=by
  classical
  obtain ⟨B,bound⟩:=bounded_thick_hull H o R D qc conn proper
  refine ⟨(proper B).toFinset,?_⟩
  intro v p h
  obtain ⟨_,⟨s,rfl⟩,k⟩:=bound v p h
  exact ⟨s,_,(proper B).mem_toFinset.mpr (ball_back s.val o B k),by rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]⟩

#print axioms thick_hull_orbits
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

