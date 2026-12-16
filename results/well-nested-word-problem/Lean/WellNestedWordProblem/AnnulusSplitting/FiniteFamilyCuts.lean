import WellNestedWordProblem.AnnulusSplitting.CutContact

/-! A finite family of shortest cuts of the same end can be intersected
without increasing complexity. The position at any remaining crossed
edge is the minimum of that family's positions at the edge. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFiniteFamilyCuts {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)
variable {ι : Type*} [DecidableEq ι] (S : ι → Set (V × Geometry.Schreier.Vertex a))

def finiteCutIntersection {b : G} (shores : ι → Set (V × Geometry.Schreier.Vertex b))
    (F : Finset ι) : Set (V × Geometry.Schreier.Vertex b) :=
  {x | ∀ i ∈ F, x ∈ shores i}

omit [DecidableEq V] [DecidableEq ι] in
private theorem finiteDifference_cutIntersection {F : Finset ι} (nonempty : F.Nonempty)
    (aligned : ∀ i j, FiniteDifference (S i) (S j)) (i : ι) :
    FiniteDifference (S i) (finiteCutIntersection S F) := by
  classical
  let disagreement (j : ι) := {x | ¬ (x ∈ S i ↔ x ∈ S j)}
  apply (F.finite_toSet.biUnion (fun j _ => aligned i j)).subset
  intro x different
  by_contra miss
  have all (j : ι) (hj : j ∈ F) : x ∈ S i ↔ x ∈ S j := by
    by_contra differs
    exact miss (mem_iUnion₂.mpr ⟨j,hj,show x ∈ disagreement j from differs⟩)
  obtain ⟨j,hj⟩ := nonempty
  exact different ⟨fun hi k hk => (all k hk).mp hi,fun h => (all j hj).mpr (h j hj)⟩

variable [Fintype V]

def cutEndpointChoices (m : ∀ i, ShortestCut v a (S i)) (F : Finset ι)
    (x : (V × Geometry.Schreier.Vertex a) × (V × Geometry.Schreier.Vertex a)) : Set EdgePosition :=
  {p | ∃ i ∈ F, ∃ e : CutEdge v a (S i), e.val = x ∧ (m i).positions e = p}

private theorem cutEndpointChoices_insert (m : ∀ i, ShortestCut v a (S i)) (i : ι)
    (F : Finset ι) (x : (V × Geometry.Schreier.Vertex a) × (V × Geometry.Schreier.Vertex a)) :
    cutEndpointChoices v a S m (insert i F) x =
      cutEndpointChoices v a S m {i} x ∪ cutEndpointChoices v a S m F x := by
  ext p
  constructor
  · rintro ⟨j,h,e,edge,pos⟩
    rcases Finset.mem_insert.mp h with equal | h
    · subst j
      exact Or.inl ⟨i,Finset.mem_singleton_self i,e,edge,pos⟩
    · exact Or.inr ⟨j,h,e,edge,pos⟩
  · rintro (⟨j,h,e,edge,pos⟩ | ⟨j,h,e,edge,pos⟩)
    · exact ⟨j,Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)),e,edge,pos⟩
    · exact ⟨j,Finset.mem_insert.mpr (Or.inr h),e,edge,pos⟩

omit [DecidableEq ι] in
private theorem cutEndpointChoices_singleton (m : ∀ i, ShortestCut v a (S i)) (i : ι) (e : CutEdge v a (S i)) :
    cutEndpointChoices v a S m {i} e.val = {(m i).positions e} := by
  ext p
  constructor
  · rintro ⟨j,h,d,equal,pos⟩
    have ji : j = i := Finset.mem_singleton.mp h
    subst j
    exact (pos.symm.trans (congrArg (m i).positions (Subtype.ext equal)))
  · intro h
    exact ⟨i,Finset.mem_singleton_self i,e,rfl,h.symm⟩

omit [DecidableEq ι] in
private theorem cutEndpointChoices_singleton_empty (m : ∀ i, ShortestCut v a (S i)) (i : ι)
    {x : (V × Geometry.Schreier.Vertex a) × (V × Geometry.Schreier.Vertex a)}
    (no : x ∉ crossingEdges (liftedGraph v a) (S i)) :
    cutEndpointChoices v a S m {i} x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨j,h,e,equal,_⟩
  obtain rfl := Finset.mem_singleton.mp h
  exact no (equal ▸ e.property)

private theorem isLeast_union_min {P : Type*} [LinearOrder P] {A B : Set P} {x y : P}
    (hx : IsLeast A x) (hy : IsLeast B y) : IsLeast (A ∪ B) (min x y) := by
  constructor
  · rcases le_total x y with xy | yx
    · rw [min_eq_left xy]
      exact Or.inl hx.1
    · rw [min_eq_right yx]
      exact Or.inr hy.1
  · rintro z (left | right)
    · exact (min_le_left x y).trans (hx.2 left)
    · exact (min_le_right x y).trans (hy.2 right)

/-- The intersection of a nonempty finite family of minima is a
minimum, with the least available endpoint at each crossing. -/
theorem exists_shortestCut_finiteIntersection (m : ∀ i, ShortestCut v a (S i))
    (aligned : ∀ i j, FiniteDifference (S i) (S j)) {F : Finset ι} (nonempty : F.Nonempty) :
    ∃ meet : ShortestCut v a (finiteCutIntersection S F),
      ∀ e, IsLeast (cutEndpointChoices v a S m F e.val) (meet.positions e) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nonempty).elim
  | @insert i F _ ih =>
    have shores : finiteCutIntersection S (insert i F) = S i ∩ finiteCutIntersection S F := by
      ext x
      change (∀ j ∈ insert i F, x ∈ S j) ↔ x ∈ S i ∧ ∀ j ∈ F, x ∈ S j
      simp only [Finset.forall_mem_insert]
    by_cases old : F.Nonempty
    · obtain ⟨previous,least⟩ := ih old
      obtain ⟨meet,positions⟩ := ShortestCut.exists_intersection v a (m i) previous
        (finiteDifference_cutIntersection a S old aligned i)
      rw [shores]
      refine ⟨meet,fun e => ?_⟩
      rw [positions,cutEndpointChoices_insert]
      by_cases x : e.val ∈ crossingEdges (liftedGraph v a) (S i)
      · let ei : CutEdge v a (S i) := ⟨e.val,x⟩
        have single : IsLeast (cutEndpointChoices v a S m {i} e.val) ((m i).positions ei) := by
          rw [cutEndpointChoices_singleton v a S m i ei]
          exact ⟨rfl,fun _ h => le_of_eq h.symm⟩
        by_cases y : e.val ∈ crossingEdges (liftedGraph v a) (finiteCutIntersection S F)
        · rw [intersectionPositions,mergeCutPositions_both _ _ _ _ e x y]
          exact isLeast_union_min single (least ⟨e.val,y⟩)
        · have empty : cutEndpointChoices v a S m F e.val = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro p ⟨j,hj,d,hd,_⟩
            have out : e.val.2 ∉ S j := (congrArg Prod.snd hd) ▸ d.property.2.2
            exact y ⟨e.property.1,e.property.2.1.2,fun h => out (h j hj)⟩
          rw [intersectionPositions,mergeCutPositions_left _ _ _ _ e x y,empty,union_empty]
          exact single
      · have y := (crossingEdges_inter_subset e.property).resolve_left x
        rw [intersectionPositions,mergeCutPositions_right _ _ _ _ e x y,
          cutEndpointChoices_singleton_empty v a S m i x,empty_union]
        exact least ⟨e.val,y⟩
    · have empty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp old
      have singleton : insert i F = {i} := by rw [empty]; rfl
      have cutSide : finiteCutIntersection S {i} = S i := by ext x; simp [finiteCutIntersection]
      rw [singleton,cutSide]
      refine ⟨m i,fun e => ?_⟩
      rw [cutEndpointChoices_singleton v a S m i e]
      exact ⟨rfl,fun _ h => le_of_eq h.symm⟩

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_shortestCut_finiteIntersection
