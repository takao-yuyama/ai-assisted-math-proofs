import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotActualBlackLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPhysicalWallSpread
import WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction

/-! Fix an uncut axis in a flat chamber. Face incidence preserves
both the cut component and the physical link coset at the initial
corner of that axis. Distinct such labels have separated origins. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotWallOrigins : DecidableEq (Hyperplane X) := Classical.decEq _

private theorem product_of_link_axes (B : Cube X) {a : Hyperplane X} (ha : a ∈ B.axes)
    (s : Finset (Hyperplane X)) (hs : s ⊆ B.axes) (off : a ∉ s) :
    B.product s hs ∈ linkGroup E (color X a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [product_empty] using (linkGroup E (color X a)).one_mem
  | @insert k s hk ih =>
    have hs' := (Finset.subset_insert k s).trans hs
    have hk' := hs (Finset.mem_insert_self k s)
    have separate : a ≠ k := fun eq => off (eq ▸ Finset.mem_insert_self k s)
    have near : E (color X a) (color X k) := B.comm a ha k hk' separate
    have fk : Cube.axis k ∈ linkGroup E (color X a) :=
      Subgroup.subset_closure ⟨color X k,Or.inl near,rfl⟩
    have eq : B.product (insert k s) hs = B.product s hs' * Cube.axis k :=
      Finset.noncommProd_insert_of_notMem' _ _ _ _ hk
    rw [eq]
    exact (linkGroup E (color X a)).mul_mem
      (ih hs' (fun mem => off (Finset.mem_insert_of_mem mem))) fk

variable [Finite L] [Finite V]
variable (o : V) {D : Finset (Hyperplane X)} {t : Mask X}

abbrev WallSite (a : Hyperplane X) := {u : FlatSite (o,0) D t // a ∈ u.val.face.axes}

def wallPosition (a : Hyperplane X) (u : WallSite (D := D) (t := t) o a) : Index E (color X a) :=
  QuotientGroup.mk (coordinate u.val.val)

variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

include sy ir in
/-- The physical hyperplane label is constant under lifted face
inclusions within the left edge of the next cut. -/
theorem wallPosition_of_face {a : Hyperplane X} {u v : WallSite (D := D) (t := t) o a}
    (h : u ≤ v) : wallPosition o a u = wallPosition o a v := by
  obtain ⟨f,read⟩ := (le_iff_coordinates sy ir u.val.val v.val.val).mp h
  have offset_disjoint : a ∉ offset f :=
    fun ha => Finset.disjoint_left.mp f.choose_spec.2.1 ha u.property
  have link : word (incidence f) ∈ linkGroup E (color X a) := by
    rw [word_face]
    exact product_of_link_axes v.val.val.face v.property (offset f) (offset_sub f) offset_disjoint
  apply QuotientGroup.eq.mpr
  rw [read,inv_mul_cancel_left]
  exact (linkGroup E (color X a)).inv_mem link

omit [Finite L] in
theorem positive_edge_at_wall_site {a : Hyperplane X}
    (u : WallSite (D := D) (t := t) o a) :
    ∃ y : V, ∃ e : X.edge (color X a) (proj X o (physicalSite o u.val)) y, wall X _ e = a := by
  rw [physicalSite_proj]
  obtain ⟨e,read⟩ := u.val.val.face.edges ∅ (Finset.empty_subset _) a u.property (Finset.notMem_empty _)
  exact ⟨_,e,read⟩

include sy ir in
/-- Origins with both the same cut component and the same physical
link coset are joined in the cut model using only link generators. -/
theorem wall_path_in_link {a : Hyperplane X}
    (u v : WallSite (D := D) (t := t) o a)
    (chambers : physicalComponent o u.val = physicalComponent o v.val)
    (physical : wallPosition o a u = wallPosition o a v) :
    ∃ g : Artin (LabelRestriction.graph E (ArtinWords.link E (color X a))),
      LabelRestriction.inclusion E (ArtinWords.link E (color X a)) g =
        (coordinate u.val.val)⁻¹ * coordinate v.val.val ∧
      Path (LabelRestriction.sublocal (ArtinWords.link E (color X a))
        (CutLocal.cut X (D : Set (Hyperplane X))))
        (u.val.val.face.corner ∅).1 g (v.val.val.face.corner ∅).1 := by
  have seen := (physicalComponent_eq o sy ir _ _).mp chambers
  have path := (flat_component_iff_cut_path sy ir u.val v.val).mp seen
  let link_ := ArtinWords.link E (color X a)
  have mem : (coordinate u.val.val)⁻¹ * coordinate v.val.val ∈ Artin.inducedSubgroup E link_ :=
    QuotientGroup.eq.mp physical
  obtain ⟨g,read⟩ := (LabelRestriction.range_eq link_).symm ▸ mem
  exact ⟨g,read,LabelRestriction.restrict_path link_ (CutLocal.cut X (D : Set _)) (read.symm ▸ path)⟩

omit [Finite L] in
/-- Two origins on different physical elevations of the same
finite hyperplane are far apart in a spread cover. -/
theorem distinct_wall_positions_apart (R : ℕ)
    (apart : ArtinWall.WallOriginsSeparate X o R)
    {a : Hyperplane X} (u v : WallSite (D := D) (t := t) o a)
    (distinct : wallPosition o a u ≠ wallPosition o a v) :
    R < dist E (coordinate u.val.val) (coordinate v.val.val) := by
  by_contra! close
  obtain ⟨x,e,label_e⟩ := positive_edge_at_wall_site o u
  obtain ⟨y,f,label_f⟩ := positive_edge_at_wall_site o v
  exact distinct (apart (color X a) (physicalSite o u.val) (physicalSite o v.val)
    x y e f (label_e.trans label_f.symm) close)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wallPosition_of_face
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.distinct_wall_positions_apart
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_path_in_link
