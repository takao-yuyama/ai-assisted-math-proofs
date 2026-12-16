import WellNestedWordProblem.CubicalGeometry.FillingImageMetric

/-! The marked quotient with the image of the original finite
generating alphabet. Its word balls are exactly images of the
original word balls. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G A T I : Type} [GroupLaw G] [GroupLaw A] {ev:T→G}

def ordinaryImage (m : Marking ev) (π : G→*A) (onto : Function.Surjective π) :
    Marking (fun t => π (ev t)) where
  letters := m.letters
  all := m.all
  symmetric := by
    intro t
    obtain ⟨s,eq⟩ := m.symmetric t
    exact ⟨s,by change π (ev s) = (π (ev t))⁻¹; rw [eq]; exact map_inv π _⟩
  generates := by
    intro q
    obtain ⟨g,rfl⟩ := onto q
    obtain ⟨w,h⟩ := m.generates g
    refine ⟨w,?_⟩
    rw [←h,group_read,group_read,map_list_prod,List.map_map]
    rfl

theorem norm_ball_lift (m : Marking ev) (π : G→*A) (o : Marking (fun t => π (ev t))) (q : A) :
    ∃g : G, π g=q ∧ m.norm.len g≤o.norm.len q := by
  obtain ⟨w,eq,len⟩ := o.shortest q
  refine ⟨(w.map ev).prod,?_,?_⟩
  · rw [group_read] at eq
    simpa only [map_list_prod,List.map_map,Function.comp_def] using eq
  · exact (group_read ev w ▸ m.read_le w).trans len.le

theorem ordinary_contract (m : Marking ev) (π : G→*A) (o : Marking (fun t => π (ev t))) (x y:G) :
    (wordDistance o).d (π x) (π y)≤(wordDistance m).d x y := by
  obtain ⟨w,eq,len⟩ := m.shortest (x⁻¹*y)
  have top := o.read_le w
  rw [group_read] at eq top
  have fix := congrArg π eq
  rw [map_list_prod,List.map_map,map_mul,map_inv] at fix
  exact (fix ▸ top).trans len.le

theorem relative_le_ordinary (m : Marking ev) (P : I→Subgroup G) (π : G→*A)
    (o : Marking (fun t => π (ev t))) (v : Marking (Subtype.val : generators m P π→A)) (x y:A) :
    (wordDistance v).d x y≤(wordDistance o).d x y := by
  obtain ⟨g,eq,len⟩ := norm_ball_lift m π o (x⁻¹*y)
  have a := image_contract m P π v 1 g
  have b := contracting m P 1 g
  change v.norm.len ((π 1)⁻¹*π g)≤_ at a
  rw [map_one,inv_one,one_mul,eq] at a
  change _≤m.norm.len (1⁻¹*g) at b
  rw [inv_one,one_mul] at b
  exact a.trans (b.trans len)

#print axioms norm_ball_lift
#print axioms ordinary_contract
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
