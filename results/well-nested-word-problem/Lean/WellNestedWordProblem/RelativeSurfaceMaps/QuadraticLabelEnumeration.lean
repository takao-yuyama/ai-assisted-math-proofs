import WNSurfaceGraphMatchedBoundaries
import WNSurfaceGraphMultiReduction
import WellNestedWordProblem.RelativeSurfaceMaps.NamedSurfaces

/-! Keep labels distinct through enumeration, deletion and cyclic
rotation of an orientable quadratic family. -/

namespace WellNestedWordProblem.SurfaceGraph.Polygon

variable {I X : Type}

/-- Regard an enumeration as an enumeration in the complement of
a label that does not occur in it. -/
def omitLabel (i : I) (L : List I) (absent : i ∉ L) : List (Other i) :=
  L.attach.map (fun j => ⟨j.val,fun eq => absent (eq ▸ j.property)⟩)

@[simp] theorem omitLabel_values (i : I) (L : List I) (absent : i ∉ L) :
    (omitLabel i L absent).map Subtype.val = L := by
  simp [omitLabel,List.map_map,Function.comp_def]

@[simp] theorem omitLabel_length (i : I) (L : List I) (absent : i ∉ L) :
    (omitLabel i L absent).length = L.length := by
  simpa only [List.length_map] using congrArg List.length (omitLabel_values i L absent)

theorem omitLabel_nodup (i : I) (L : List I) (absent : i ∉ L) (no : L.Nodup) :
    (omitLabel i L absent).Nodup :=
  List.Nodup.of_map Subtype.val (by rw [omitLabel_values]; exact no)

theorem omitLabel_mem (i : I) (L : List I) (absent : i ∉ L)
    (k : Other i) (h : k.val ∈ L) : k ∈ omitLabel i L absent := by
  rw [← omitLabel_values i L absent,List.mem_map] at h
  obtain ⟨j,hj,eq⟩ := h
  exact (Subtype.ext eq : j = k) ▸ hj

theorem omitLabel_flatMap (i : I) (L : List I) (absent : i ∉ L) (w : I → Word X) :
    (omitLabel i L absent).flatMap (w ∘ Subtype.val) = L.flatMap w := by
  calc
    (omitLabel i L absent).flatMap (w ∘ Subtype.val) =
        ((omitLabel i L absent).map Subtype.val).flatMap w :=
      (List.flatMap_map Subtype.val w (omitLabel i L absent)).symm
    _ = L.flatMap w := by rw [omitLabel_values]

/-- A distinguished label and the other labels form a disjoint sum. -/
def addLabelEquiv (i : I) (S : Type) [Unique S] [DecidableEq I] : Other i ⊕ S ≃ I where
  toFun := Sum.elim Subtype.val (fun _ => i)
  invFun j := if h : j = i then .inr default else .inl ⟨j,h⟩
  left_inv := by
    rintro (⟨j,h⟩|k)
    · simp [h]
    · simp [Subsingleton.elim default k]
  right_inv := by
    intro j
    by_cases h : j = i <;> simp [h]

@[simp] theorem add_label_left (i : I) (S : Type) [Unique S] [DecidableEq I] (j : Other i) :
    addLabelEquiv i S (.inl j) = j.val := rfl

@[simp] theorem add_label_right (i : I) (S : Type) [Unique S] [DecidableEq I] (j : S) :
    addLabelEquiv i S (.inr j) = i := rfl

/-- Reading a cyclic rotation differs by conjugation with its prefix. -/
theorem value_rotate_prefix {G : Type} [Group G] (f : X → G) (left right : Word X) :
    value f (left ++ right) =
      value f left * value f (right ++ left) * (value f left)⁻¹ := by
  simp only [val_append]
  group

end WellNestedWordProblem.SurfaceGraph.Polygon

#print axioms WellNestedWordProblem.SurfaceGraph.Polygon.omitLabel_mem
#print axioms WellNestedWordProblem.SurfaceGraph.Polygon.addLabelEquiv
