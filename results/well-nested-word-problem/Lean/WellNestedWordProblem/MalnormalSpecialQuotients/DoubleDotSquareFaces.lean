import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotEdgeFaces

/-! The four actual elevated edges of a commuting square occur
as faces of one cube of the double-dot cover. This assertion
keeps track of parallel edges with distinct initial vertices. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type} {E:L→L→Prop} {X:Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotSquareFaces : DecidableEq (Hyperplane X):=Classical.decEq _

theorem positive_square_coordinates {a b:L} (comm:E a b) (rev:E b a) (apart:a≠b)
    {x y z w:Sheets X} (xy:(cover X).edge a x y) (xz:(cover X).edge b x z)
    (yw:(cover X).edge b y w) (zw:(cover X).edge a z w) :
    ∃C:Cube X,C.axes={axisOf xy,axisOf xz} ∧ C.corner ∅=x ∧ C.corner {axisOf xz}=z ∧ Face (line xy) C ∧ Face (line xz) C ∧ Face (line yw) C ∧ Face (line zw) C := by
  let h:=axisOf xy
  let k:=axisOf xz
  have neq:h≠k:=fun e=>apart (congrArg (color X) e)
  have he:axisOf zw=h:=(parallel X true true a b (.inl comm) xy.choose xz.choose yw.choose zw.choose).symm
  have ke:axisOf yw=k:=(parallel X true true b a (.inr comm) xz.choose xy.choose zw.choose yw.choose).symm
  let C:=box h k neq (show adj X h k from comm) (show adj X k h from rev)
    (refines X a xy.choose) (refines X b xz.choose)
    (show (refined X).edge k y.1 w.1 from ⟨yw.choose,ke⟩)
    (show (refined X).edge h z.1 w.1 from ⟨zw.choose,he⟩) x.2
  have axes:C.axes={h,k}:=rfl
  have at_x:C.corner ∅=x:=by apply Prod.ext <;> simp [C,box,corner]
  have at_y:C.corner {h}=y:=by
    apply Prod.ext
    · simp [C,box,corner,neq.symm]
    · change x.2+bits X {h}=y.2
      rw [bits_singleton]; exact xy.choose_spec.symm
  have at_z:C.corner {k}=z:=by
    apply Prod.ext
    · simp [C,box,corner,neq]
    · change x.2+bits X {k}=z.2
      rw [bits_singleton]; exact xz.choose_spec.symm
  have at_w:C.corner {h,k}=w:=by
    apply Prod.ext
    · simp [C,box,corner]
    · have shut:w.2=y.2+unit X k:=by rw [←ke]; exact yw.choose_spec
      change x.2+bits X {h,k}=w.2
      rw [shut,show y.2=x.2+unit X h from xy.choose_spec]
      have dis:Disjoint ({h}:Finset _) {k}:=Finset.disjoint_singleton_right.mpr (by simpa using neq.symm)
      rw [show ({h,k}:Finset _)={h}∪{k} by simp,bits_union X dis,bits_singleton,bits_singleton,add_assoc]
  have ha:h∈C.axes:=by simp [axes]
  have ka:k∈C.axes:=by simp [axes]
  refine ⟨C,axes,at_x,at_z,line_face xy C ∅ (Finset.empty_subset _) h ha (Finset.notMem_empty _) rfl at_x (by simpa using at_y),
    line_face xz C ∅ (Finset.empty_subset _) k ka (Finset.notMem_empty _) rfl at_x (by simpa using at_z),?_,?_⟩
  · apply line_face yw C {h} (Finset.singleton_subset_iff.mpr ha) k ka (by simpa using neq.symm) ke at_y
    simpa only [Finset.pair_comm k h] using at_w
  · exact line_face zw C {k} (Finset.singleton_subset_iff.mpr ka) h ha (by simpa using neq) he at_z at_w

theorem positive_square {a b:L} (comm:E a b) (rev:E b a) (apart:a≠b)
    {x y z w:Sheets X} (xy:(cover X).edge a x y) (xz:(cover X).edge b x z)
    (yw:(cover X).edge b y w) (zw:(cover X).edge a z w) :
    ∃C:Cube X,Face (line xy) C ∧ Face (line xz) C ∧ Face (line yw) C ∧ Face (line zw) C := by
  obtain ⟨C,_,_,_,first,second,third,fourth⟩ :=
    positive_square_coordinates comm rev apart xy xz yw zw
  exact ⟨C,first,second,third,fourth⟩

#print axioms positive_square_coordinates
#print axioms positive_square
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

