import WellNestedWordProblem.CubicalGeometry.FillingQuasiconvexProducts
import WellNestedWordProblem.CubicalGeometry.FillingProjectedPolygons

/-! A prescribed quotient prefix or suffix is one factor of
bounded polygonal complexity, regardless of its length. Absorption
retains its endpoint and cannot increase its electric length. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T A I : Type} [GroupLaw G] [GroupLaw A] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}
  {N : (i:I)→Subgroup (P i)}

theorem tight_preimage (m : Marking ev) (P : I→Subgroup G) (π : G→*A)
    (v : Marking (Subtype.val : generators m P π → A)) (a : A) :
    ∃x : G,π x=a ∧ cutLength m P x=v.norm.len a := by
  obtain ⟨r,rep,len⟩ := v.shortest a
  obtain ⟨w,proj,small⟩ := lift_alphabet m P π r
  rw [group_read] at rep
  have value : π (read w)=a := by rw [←projected_prod,proj,rep]
  have straight := straight_lift π v w small (by rw [proj,rep,List.length_map,len])
  have size := congrArg List.length proj
  simp only [projected,List.length_map] at size
  exact ⟨read w,value,straight.2.trans (size.trans len)⟩

def segmentSet (m : Marking ev) (P : I→Subgroup G) (π : G→*A) (a : A) (n : Nat) : Set G :=
  {g | π g=a ∧ cutLength m P g≤n}

theorem segment_factor (m : Marking ev) (P : I→Subgroup G) {N : (i:I)→Subgroup (P i)} (π : G→*A)
    (kills : ∀i (h : P i),h∈N i → π h.val=1) (a : A) (n : Nat) (g : G) (ok : g∈segmentSet m P π a n) :
    ∃w : List (Letter P),read w=g ∧ PreparedFactor m N (segmentSet m P π a n) 1 w := by
  obtain ⟨w,val,straight⟩ := electric_word m P g
  refine ⟨w,val,val ▸ ok,⟨[w],by simp,le_rfl,by simpa using straight⟩,?_⟩
  intro l r i h k pat rel
  have match_ : π k.val=π h.val := by
    apply mul_inv_eq_one.mp
    simpa using kills i (k*h⁻¹) rel
  refine ⟨?_,?_⟩
  · have code := ok.1
    rw [←val,pat,read_append,read_cons] at code
    simpa only [read_append,read_cons,Letter.value,map_mul,match_] using code
  · have small (t) (ht : t∈l++.peripheral i k::r) : Small m t := by
      rcases List.mem_append.mp ht with left|right
      · exact straight.1 t (pat ▸ List.mem_append_left _ left)
      · rcases List.mem_cons.mp right with rfl|after
        · trivial
        · exact straight.1 t (pat ▸ List.mem_append_right _ (List.mem_cons_of_mem _ after))
    have bound := word_length_bound (1:G) _ small
    rw [one_mul] at bound
    have size : (l++.peripheral i k::r).length=w.length := by simp [pat]
    exact bound.trans (size ▸ (straight.2 ▸ val ▸ ok.2))

#print axioms tight_preimage
#print axioms segment_factor
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
