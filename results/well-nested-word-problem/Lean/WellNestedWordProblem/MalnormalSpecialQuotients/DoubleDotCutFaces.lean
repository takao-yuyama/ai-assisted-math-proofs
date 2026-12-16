import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChamberCuts

/-! In a partial parity chamber, fix the already-cut coordinates of
each black cube. The remaining face is well defined and monotone in
the actual face order. Any new, uncut axis is retained. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotCutFaces : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The face with the given free axes and the other chosen axes fixed
at their positive endpoints. -/
def faceAt (C : Cube X) (free fixed : Finset (Hyperplane X))
    (sub : free ⊆ C.axes) (bound : fixed ⊆ C.axes) (apart : Disjoint fixed free) : Cube X where
  axes := free
  sheet := (C.corner fixed).2
  point s := C.point (fixed ∪ (s ∩ free))
  support s := by
    rw [Finset.inter_assoc,Finset.inter_self]
  edges := by
    intro s hs a ha off
    have not_fixed : a ∉ fixed := fun h => Finset.disjoint_left.mp apart h ha
    have h₁ : s ∩ free = s := Finset.inter_eq_left.mpr hs
    have h₂ : insert a s ∩ free = insert a s :=
      Finset.inter_eq_left.mpr (Finset.insert_subset ha hs)
    have perm : fixed ∪ insert a s = insert a (fixed ∪ s) := by
      ext j
      simp only [Finset.mem_union,Finset.mem_insert]
      tauto
    rw [h₁,h₂,perm]
    exact C.edges _ (Finset.union_subset bound (hs.trans sub)) a (sub ha)
      (fun h => (Finset.mem_union.mp h).elim not_fixed off)
  comm a ha b hb ne := C.comm a (sub ha) b (sub hb) ne

theorem corner_faceAt (C : Cube X) {free fixed : Finset (Hyperplane X)}
    (sub : free ⊆ C.axes) (bound : fixed ⊆ C.axes) (apart : Disjoint fixed free)
    {s : Finset (Hyperplane X)} (hs : s ⊆ free) :
    (faceAt C free fixed sub bound apart).corner s = C.corner (fixed ∪ s) := by
  apply Prod.ext
  · change C.point (fixed ∪ (s ∩ free)) = _
    rw [Finset.inter_eq_left.mpr hs]
    rfl
  · change C.sheet + bits X fixed + bits X s = C.sheet + bits X (fixed ∪ s)
    rw [bits_union X (apart.mono_right hs),add_assoc]

theorem faceAt_face (C : Cube X) {free fixed : Finset (Hyperplane X)}
    (sub : free ⊆ C.axes) (bound : fixed ⊆ C.axes) (apart : Disjoint fixed free) :
    Face (faceAt C free fixed sub bound apart) C :=
  ⟨fixed,bound,apart,sub,fun _ hs => corner_faceAt C sub bound apart hs⟩

/-- Restriction to the indicated parity coordinates of a black cube. -/
def PartialSheet (C : Cube X) (D : Finset (Hyperplane X)) (t : Mask X) : Prop :=
  ∃ s ⊆ C.axes, ∀ h ∈ D,(C.corner s).2 h = t h

private theorem same_cut_coordinates (C : Cube X) (D : Finset (Hyperplane X))
    {s u : Finset (Hyperplane X)}
    (same : ∀ j ∈ D,(C.corner s).2 j = (C.corner u).2 j) : s ∩ D = u ∩ D := by
  ext j
  rw [Finset.mem_inter,Finset.mem_inter]
  by_cases h : j ∈ D
  · have code := add_left_cancel (same j h)
    change (if j ∈ s then (1 : ZMod 2) else 0) = (if j ∈ u then 1 else 0) at code
    by_cases hs : j ∈ s <;> by_cases hu : j ∈ u <;> simp_all
  · simp [h]

def cutFace (C : Cube X) {D : Finset (Hyperplane X)} {t : Mask X}
    (fit : PartialSheet C D t) : Cube X :=
  faceAt C (C.axes \ D) (fit.choose ∩ D) Finset.sdiff_subset
    (Finset.inter_subset_left.trans fit.choose_spec.1) (by
      rw [Finset.disjoint_left]
      intro a infree h
      exact (Finset.mem_sdiff.mp h).2 ((Finset.mem_inter.mp infree).2))

@[simp] theorem cutFace_axes (C : Cube X) {D : Finset (Hyperplane X)} {t : Mask X}
    (fit : PartialSheet C D t) : (cutFace C fit).axes = C.axes \ D := rfl

theorem cutFace_face (C : Cube X) {D : Finset (Hyperplane X)} {t : Mask X}
    (fit : PartialSheet C D t) : Face (cutFace C fit) C :=
  faceAt_face C _ _ _

theorem corner_cutFace (C : Cube X) {D : Finset (Hyperplane X)} {t : Mask X}
    (fit : PartialSheet C D t) {s : Finset (Hyperplane X)} (hs : s ⊆ C.axes \ D) :
    (cutFace C fit).corner s = C.corner ((fit.choose ∩ D) ∪ s) :=
  corner_faceAt C _ _ _ hs

theorem cutFace_fits (C : Cube X) {D : Finset (Hyperplane X)} {t : Mask X}
    (fit : PartialSheet C D t) : PartialSheet (cutFace C fit) D t := by
  refine ⟨∅,Finset.empty_subset _,?_⟩
  intro j hj
  rw [corner_cutFace C fit (Finset.empty_subset _),Finset.union_empty]
  simpa only [Cube.corner,Pi.add_apply,bits,Finset.mem_inter,hj,and_true] using fit.choose_spec.2 j hj

/-- A face inclusion in a partial chamber projects to a face
inclusion after fixing the already-cut coordinates. -/
theorem cutFace_monotone {A B : Cube X} {D : Finset (Hyperplane X)} {t : Mask X}
    (fitA : PartialSheet A D t) (fitB : PartialSheet B D t) (face : Face A B) :
    Face (cutFace A fitA) (cutFace B fitB) := by
  obtain ⟨offset,inside,disjoint_,sub,read⟩ := face
  let a := fitA.choose ∩ D
  let b := fitB.choose ∩ D
  have match_ : (offset ∪ fitA.choose) ∩ D = b :=
    same_cut_coordinates B D (fun j hj =>
      (congrFun (congrArg (fun x : Sheets X => x.2) (read _ fitA.choose_spec.1)) j).symm.trans
        ((fitA.choose_spec.2 j hj).trans (fitB.choose_spec.2 j hj).symm))
  have coords : b = (offset ∩ D) ∪ a := by
    rw [←match_]
    ext z
    simp only [a,Finset.mem_inter,Finset.mem_union]
    tauto
  have restrict_sub : A.axes \ D ⊆ B.axes \ D := fun x hx =>
    Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
  refine ⟨offset \ D,?_,?_,restrict_sub,?_⟩
  · intro x hx
    obtain ⟨ho,off⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨inside ho,off⟩
  · rw [Finset.disjoint_left]
    intro x hx ha
    exact Finset.disjoint_left.mp disjoint_ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp ha).1
  · intro s hs
    have fromB : (offset \ D) ∪ s ⊆ B.axes \ D :=
      Finset.union_subset (fun x hx =>
        Finset.mem_sdiff.mpr ⟨inside (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩)
        (hs.trans restrict_sub)
    have fromA : a ∪ s ⊆ A.axes :=
      Finset.union_subset (Finset.inter_subset_left.trans fitA.choose_spec.1)
        (hs.trans Finset.sdiff_subset)
    rw [corner_cutFace A fitA hs,corner_cutFace B fitB fromB,read _ fromA]
    apply congrArg B.corner
    change offset ∪ (a ∪ s) = b ∪ ((offset \ D) ∪ s)
    rw [coords]
    ext x
    by_cases hx : x ∈ D <;> simp [a,hx,Finset.mem_sdiff]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.cutFace_fits
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.cutFace_monotone
