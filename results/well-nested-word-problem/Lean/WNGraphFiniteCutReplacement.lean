import WNGraphMinimumCut
import WNGraphFiniteQuotientEnds

/-! A finite replacement can be transferred through a graph covering
that is injective on the affected vertices and their neighbours. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {X Y : Type} {D : SimpleGraph X} {E : SimpleGraph Y}

/-- The vertices of a set together with all their neighbours. -/
def closedNeighborhood (D : SimpleGraph X) (F : Set X) : Set X :=
  F ∪ ⋃ x ∈ F, D.neighborSet x

theorem mem_closedNeighborhood_of_mem {F : Set X} {x : X} (hx : x ∈ F) :
    x ∈ closedNeighborhood D F := Or.inl hx

theorem mem_closedNeighborhood_of_adj {F : Set X} {x y : X} (hx : x ∈ F) (xy : D.Adj x y) :
    y ∈ closedNeighborhood D F := Or.inr (mem_iUnion₂.mpr ⟨x,hx,xy⟩)

theorem closedNeighborhood_finite [D.LocallyFinite] {F : Set X} (finite : F.Finite) :
    (closedNeighborhood D F).Finite :=
  finite.union (finite.biUnion fun x _ => Set.toFinite (D.neighborSet x))

/-- The ordered edges with an endpoint in the prescribed set. -/
def touchingEdges (D : SimpleGraph X) (F : Set X) : Set (X × X) :=
  {e | D.Adj e.1 e.2 ∧ (e.1 ∈ F ∨ e.2 ∈ F)}

theorem endpoints_mem_closedNeighborhood {F : Set X} {e : X × X} (touch : e ∈ touchingEdges D F) :
    e.1 ∈ closedNeighborhood D F ∧ e.2 ∈ closedNeighborhood D F := by
  rcases touch.2 with hx | hy
  · exact ⟨mem_closedNeighborhood_of_mem hx,mem_closedNeighborhood_of_adj hx touch.1⟩
  · exact ⟨mem_closedNeighborhood_of_adj hy touch.1.symm,mem_closedNeighborhood_of_mem hy⟩

variable (π : D →g E) {F : Set X}

theorem touchingEdges_map {e : X × X} (touch : e ∈ touchingEdges D F) :
    (π e.1,π e.2) ∈ touchingEdges E (π '' F) :=
  ⟨π.map_adj touch.1,touch.2.imp (fun hx => mem_image_of_mem _ hx) (fun hy => mem_image_of_mem _ hy)⟩

theorem touchingEdges_lift
    (lift : ∀ {x : X} {y : Y}, E.Adj (π x) y → ∃ z, D.Adj x z ∧ π z = y)
    {e : Y × Y} (touch : e ∈ touchingEdges E (π '' F)) :
    ∃ d ∈ touchingEdges D F, (π d.1,π d.2) = e := by
  rcases touch.2 with ⟨x,hx,first⟩ | ⟨x,hx,last⟩
  · obtain ⟨y,xy,second⟩ := lift (first.symm ▸ touch.1)
    exact ⟨(x,y),⟨xy,Or.inl hx⟩,Prod.ext first second⟩
  · obtain ⟨y,xy,first⟩ := lift (last.symm ▸ touch.1.symm)
    exact ⟨(y,x),⟨xy.symm,Or.inr hx⟩,Prod.ext first last⟩

theorem touchingEdges_injOn (injective : Set.InjOn π (closedNeighborhood D F)) :
    Set.InjOn (fun e : X × X => (π e.1,π e.2)) (touchingEdges D F) := by
  intro e he d hd same
  obtain ⟨ex,ey⟩ := endpoints_mem_closedNeighborhood he
  obtain ⟨dx,dy⟩ := endpoints_mem_closedNeighborhood hd
  exact Prod.ext (injective ex dx (congrArg Prod.fst same)) (injective ey dy (congrArg Prod.snd same))

/-- Replace the old colours on the image of a finite set by the new
colours prescribed there. -/
def projectedReplacement (π : X → Y) (F W : Set X) (A : Set Y) : Set Y :=
  (A \ π '' F) ∪ π '' (W ∩ F)

theorem mem_projectedReplacement_outside {W : Set X} {A : Set Y} {y : Y} (hy : y ∉ π '' F) :
    y ∈ projectedReplacement π F W A ↔ y ∈ A := by
  constructor
  · rintro (⟨h,_⟩ | ⟨x,h,rfl⟩)
    · exact h
    · exact (hy ⟨x,h.2,rfl⟩).elim
  · exact fun h => Or.inl ⟨h,hy⟩

theorem projectedReplacement_finiteDifference {W : Set X} {A : Set Y} (finite : F.Finite) :
    FiniteDifference A (projectedReplacement π F W A) := by
  apply (finite.image π).subset
  intro y different
  by_contra absent
  exact different (mem_projectedReplacement_outside π absent).symm

theorem mem_projectedReplacement_of_near {W : Set X} {A : Set Y}
    (injective : Set.InjOn π (closedNeighborhood D F))
    (outside : ∀ x ∉ F, x ∈ W ↔ π x ∈ A) {x : X} (hx : x ∈ closedNeighborhood D F) :
    π x ∈ projectedReplacement π F W A ↔ x ∈ W := by
  by_cases h : x ∈ F
  · constructor
    · rintro (⟨_,no⟩ | ⟨y,⟨wy,fy⟩,eq⟩)
      · exact (no ⟨x,h,rfl⟩).elim
      · exact injective (mem_closedNeighborhood_of_mem fy) hx eq ▸ wy
    · exact fun w => Or.inr ⟨x,⟨w,h⟩,rfl⟩
  · have outside_image : π x ∉ π '' F := by
      rintro ⟨y,hy,eq⟩
      exact h (injective (mem_closedNeighborhood_of_mem hy) hx eq ▸ hy)
    exact (mem_projectedReplacement_outside π outside_image).trans (outside x h).symm

/-- The local weight counts only the crossing edges touching a
prescribed vertex set. -/
noncomputable abbrev localCutWeight (D : SimpleGraph X) (F S : Set X) : ℕ :=
  (crossingEdges D S ∩ touchingEdges D F).ncard

/-- Restrict the correspondence of touching edges to the edges with
the indicated opposite colours. -/
theorem image_localCrossingEdges
    (lift : ∀ {x : X} {y : Y}, E.Adj (π x) y → ∃ z, D.Adj x z ∧ π z = y)
    {S : Set X} {T : Set Y} (colours : ∀ x ∈ closedNeighborhood D F, x ∈ S ↔ π x ∈ T) :
    (fun e : X × X => (π e.1,π e.2)) '' (crossingEdges D S ∩ touchingEdges D F) =
      crossingEdges E T ∩ touchingEdges E (π '' F) := by
  ext e
  constructor
  · rintro ⟨d,⟨cut,touch⟩,rfl⟩
    obtain ⟨left,right⟩ := endpoints_mem_closedNeighborhood touch
    exact ⟨⟨π.map_adj cut.1,(colours _ left).mp cut.2.1,mt (colours _ right).mpr cut.2.2⟩,
      touchingEdges_map π touch⟩
  · rintro ⟨cut,touch⟩
    obtain ⟨d,near,rfl⟩ := touchingEdges_lift π lift touch
    obtain ⟨left,right⟩ := endpoints_mem_closedNeighborhood near
    exact ⟨d,⟨⟨near.1,(colours _ left).mpr cut.2.1,mt (colours _ right).mp cut.2.2⟩,near⟩,rfl⟩

theorem localCutWeight_map
    (lift : ∀ {x : X} {y : Y}, E.Adj (π x) y → ∃ z, D.Adj x z ∧ π z = y)
    (injective : Set.InjOn π (closedNeighborhood D F))
    {S : Set X} {T : Set Y} (colours : ∀ x ∈ closedNeighborhood D F, x ∈ S ↔ π x ∈ T) :
    localCutWeight D F S = localCutWeight E (π '' F) T := by
  change (crossingEdges D S ∩ touchingEdges D F).ncard =
    (crossingEdges E T ∩ touchingEdges E (π '' F)).ncard
  rw [← image_localCrossingEdges π lift colours]
  exact ((touchingEdges_injOn π injective).mono inter_subset_right).ncard_image.symm

/-- For two finite cuts that agree off a vertex set, the global weight
ordering is exactly the ordering on the edges touching the set. -/
theorem localCutWeight_le_iff [D.LocallyFinite] {A B : Set X}
    (a : FiniteCut D A) (b : FiniteCut D B) (outside : ∀ x ∉ F, x ∈ A ↔ x ∈ B) :
    localCutWeight D F A ≤ localCutWeight D F B ↔ (crossingEdges D A).ncard ≤ (crossingEdges D B).ncard := by
  let T := touchingEdges D F
  let E₁ := crossingEdges D A
  let E₂ := crossingEdges D B
  have agreement : E₁ \ T = E₂ \ T := by
    ext e
    constructor <;> rintro ⟨⟨adj,inside,outside'⟩,absent⟩
    · have hx : e.1 ∉ F := fun h => absent ⟨adj,Or.inl h⟩
      have hy : e.2 ∉ F := fun h => absent ⟨adj,Or.inr h⟩
      exact ⟨⟨adj,(outside _ hx).mp inside,mt (outside _ hy).mpr outside'⟩,absent⟩
    · have hx : e.1 ∉ F := fun h => absent ⟨adj,Or.inl h⟩
      have hy : e.2 ∉ F := fun h => absent ⟨adj,Or.inr h⟩
      exact ⟨⟨adj,(outside _ hx).mpr inside,mt (outside _ hy).mp outside'⟩,absent⟩
  have split {H : Set (X × X)} (finite : H.Finite) : H.ncard = (H \ T).ncard + (H ∩ T).ncard := by
    have union : (H \ T) ∪ (H ∩ T) = H := by ext e; simp
    rw [← Set.ncard_union_eq (s := H \ T) (t := H ∩ T)
      (Set.disjoint_left.mpr (fun _ h h' => h.2 h'.2)) finite.sdiff (finite.inter_of_left _),union]
  change (E₁ ∩ T).ncard ≤ (E₂ ∩ T).ncard ↔ E₁.ncard ≤ E₂.ncard
  rw [split a.finite_crossingEdges,split b.finite_crossingEdges,agreement,Nat.add_le_add_iff_left]

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.localCutWeight_map
#print axioms WellNestedWordProblem.GraphEnds.localCutWeight_le_iff
