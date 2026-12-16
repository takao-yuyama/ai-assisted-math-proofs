import WNGeometryBoundaryDirections

/-! The coherent directions always have a common support in the
original compact continuum. The corresponding boundary point agrees
at every coordinate other than a possible cut at the support itself. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree

variable {X : Type} [TopologicalSpace X]

def Accepts (v : Completion X) (p : CutPoint X) (A : SingletonCut p.val) : Prop :=
  v.val p = none ∨ ∃ a : Puncture p.val, v.val p = some (directionOf a) ∧ a.val ∈ A.left

def Supports (v : Completion X) (x : X) : Prop :=
  ∀ (p : CutPoint X) (A : SingletonCut p.val), Accepts v p A → x ∈ A.left

private theorem accepts_toward {v : Completion X} {p q : CutPoint X} (ne : p ≠ q)
    (headed : v.val p = some (toward ne)) {A : SingletonCut p.val} (accepts : Accepts v p A) :
    q.val ∈ A.left := by
  rcases accepts with none | ⟨a, ha, good⟩
  · rw [headed] at none
    simp at none
  · have eq : toward ne = directionOf a := Option.some.inj (headed.symm.trans ha)
    have compare := (Quotient.exact eq : (directionSetoid p.val).r
      ⟨q.val, fun e => ne (Subtype.ext e.symm)⟩ a)
    exact (compare A).mpr good

theorem exists_support [ConnectedSpace X] [CompactSpace X] (v : Completion X) :
    ∃ x : X, Supports v x := by
  let I := (p : CutPoint X) × {A : SingletonCut p.val // Accepts v p A}
  let A (i : I) := i.2.val
  obtain ⟨x, all⟩ := singleton_sides_helly A (by
    intro i j
    have pi : i.1.val ∈ (A i).left ∩ (A i).right := (A i).seam ▸ mem_singleton _
    have pj : j.1.val ∈ (A j).left ∩ (A j).right := (A j).seam ▸ mem_singleton _
    by_cases eq : i.1 = j.1
    · have same : i.1.val = j.1.val := congrArg Subtype.val eq
      exact ⟨i.1.val, pi.1, same.symm ▸ pj.1⟩
    rcases v.property eq with towardJ | towardI
    · exact ⟨j.1.val, accepts_toward eq towardJ i.2.property, pj.1⟩
    · exact ⟨i.1.val, pi.1, accepts_toward (Ne.symm eq) towardI j.2.property⟩)
  exact ⟨x, fun p B h => mem_iInter.mp all ⟨p, ⟨B, h⟩⟩⟩

theorem support_agrees {v : Completion X} {x : X} (h : Supports v x)
    (p : CutPoint X) (ne : x ≠ p.val) : v.val p = pointValue x p := by
  classical
  have value : pointValue x p = some (directionOf ⟨x, ne⟩) := by simp [pointValue, ne]
  cases hv : v.val p with
  | none =>
    obtain ⟨A⟩ := p.property
    have both : x ∈ A.left ∩ A.right :=
      ⟨h p A (Or.inl hv), h p A.swap (Or.inl hv)⟩
    exact (ne (show x ∈ ({p.val} : Set X) from A.seam ▸ both)).elim
  | some d =>
    obtain ⟨a, ha⟩ := Quotient.exists_rep d
    change directionOf a = d at ha
    have eq : directionOf a = directionOf (⟨x, ne⟩ : Puncture p.val) := by
      by_contra diff
      obtain ⟨A, left, right⟩ := (direction_ne_iff_separates a ⟨x, ne⟩).mp diff
      have aleft : a.val ∈ A.left :=
        (show a.val ∈ A.left ∪ A.right from A.cover ▸ mem_univ _).resolve_right left
      exact right (h p A (Or.inr ⟨a, hv.trans (congrArg some ha.symm), aleft⟩))
    exact (congrArg some (ha.symm.trans eq)).trans value.symm

theorem supports_iff_agrees (v : Completion X) (x : X) :
    Supports v x ↔ ∀ p : CutPoint X, x ≠ p.val → v.val p = pointValue x p := by
  classical
  refine ⟨fun h p ne => support_agrees h p ne, ?_⟩
  intro agrees p A accepts
  by_cases atCentre : x = p.val
  · exact (show x ∈ A.left ∩ A.right from A.seam ▸ (show x ∈ {p.val} from atCentre)).1
  have same : v.val p = some (directionOf ⟨x, atCentre⟩) := by
    rw [agrees p atCentre]
    simp [pointValue, atCentre]
  rcases accepts with no | ⟨y, yes, left⟩
  · rw [same] at no
    cases no
  · have ordered : (directionSetoid p.val).r ⟨x, atCentre⟩ y :=
      Quotient.exact (Option.some.inj (same.symm.trans yes))
    exact (ordered A).mpr left

theorem isClosed_support (v : Completion X) : IsClosed {x | Supports v x} := by
  have eq : {x | Supports v x} =
      ⋂ (p : CutPoint X) (A : SingletonCut p.val) (_ : Accepts v p A), A.left := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, Supports]
  rw [eq]
  exact isClosed_iInter fun _ => isClosed_iInter fun A => isClosed_iInter fun _ => A.leftClosed

theorem finite_interval_of_support [ConnectedSpace X] {v : Completion X} {x : X} (h : Supports v x) :
    (Point.interval toward v (boundaryPoint x)).Finite := by
  rw [Point.finite_interval_iff (fun p : CutPoint X => boundaryPoint p.val) boundaryPoint_center]
  apply ((finite_singleton x).preimage (f := (Subtype.val : CutPoint X → X))
    Subtype.val_injective.injOn).subset
  intro p apart
  by_contra outside
  exact apart (support_agrees h p (Ne.symm outside))

/-- A point in the direction model shares its finite-interval class with
a point of the original continuum. There can be at most one discrepancy. -/
theorem exists_boundary_representative [ConnectedSpace X] [CompactSpace X] (v : Completion X) :
    ∃ x : X, (Point.interval toward v (boundaryPoint x)).Finite ∧
      ∀ p : CutPoint X, x ≠ p.val → v.val p = (boundaryPoint x).val p := by
  obtain ⟨x, h⟩ := exists_support v
  exact ⟨x, finite_interval_of_support h, fun p ne => support_agrees h p ne⟩

#print axioms exists_support
#print axioms support_agrees
#print axioms supports_iff_agrees
#print axioms isClosed_support
#print axioms finite_interval_of_support
#print axioms exists_boundary_representative

end WellNestedWordProblem.Geometry.RayBoundary.CutTree
