import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedSquares

/-! A mixed attachment onto a retained black cube contains a
mixed attachment onto any initial black edge of that cube. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} {Q : Peripheral X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRedEdgeRestriction : DecidableEq (Hyperplane X) := Classical.decEq _

private theorem single_congr_endpoints {b : L} {x y u v : V}
    (e : X.edge b x y) (f : X.edge b u v) (left : x = u) (right : y = v) {s t : Mask X}
    (sheet : s = t) : Cube.single b e s = Cube.single b f t := by
  subst u
  subst v
  subst t
  rfl

/-- The red lift of a specified initial black edge can be taken
inside the red cube to which the black cube is attached. -/
theorem red_face_above_initial_edge (R : RedCube Q) (C : Cube X)
    (face : Cube.Face C R.base) (h : Hyperplane X) (kept : h ∈ C.axes)
    (e : (cover X).edge (color X h) (C.corner ∅) (C.corner {h})) :
    ∃ S : RedCube Q, Face S R ∧ S.base = Cube.line e := by
  obtain ⟨s,sub,separate,incl,corners⟩ := face
  have off : h ∉ s := fun has => Finset.disjoint_left.mp separate has kept
  have in_R := incl kept
  have left : C.corner ∅ = R.base.corner s := by
    simpa only [Finset.union_empty] using corners ∅ (Finset.empty_subset _)
  have right : C.corner {h} = R.base.corner (insert h s) := by
    simpa only [show s ∪ {h} = insert h s by ext; simp] using corners {h} (Finset.singleton_subset_iff.mpr kept)
  let r := R.edges s sub h in_R off
  let t := (R.base.corner s).2
  let S := single Q (color X h) r t
  have end₁ : Q.vertex (R.point s) = (C.corner ∅).1 :=
    (R.projects s).trans (congrArg Prod.fst left).symm
  have end₂ : Q.vertex (R.point (insert h s)) = (C.corner {h}).1 :=
    (R.projects (insert h s)).trans (congrArg Prod.fst right).symm
  have eq : S.base = Cube.line e :=
    single_congr_endpoints (Q.map_edge _ r) e.choose end₁ end₂ (congrArg Prod.snd left).symm
  have edge_id : wall X (color X h) (Q.map_edge (color X h) r) = h := by
    have own : wall X (color X h) e.choose = h := by
      exact (C.edges ∅ (Finset.empty_subset _) h kept (Finset.notMem_empty _)).choose_spec
    have stem := congrArg Cube.axes eq
    change {wall X _ (Q.map_edge _ r)} = {Cube.axisOf e} at stem
    exact (Finset.singleton_inj.mp stem).trans own
  refine ⟨S,?_,eq⟩
  apply single_face _ r t R s sub
  · rw [edge_id]
    exact in_R
  · rw [edge_id]
    exact off
  · rfl
  · rw [edge_id]
    apply Prod.ext
    · rfl
    · have step := R.base.edge sub in_R off
      have sheet := step.choose_spec
      change (R.base.corner (insert h s)).2 = t+unit X (wall X _ step.choose) at sheet
      show (R.base.corner (insert h s)).2 = t+unit X h
      rw [show wall X _ step.choose = h from (R.base.edges s sub h in_R off).choose_spec] at sheet
      exact sheet

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube.red_face_above_initial_edge
