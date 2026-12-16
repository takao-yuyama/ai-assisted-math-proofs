import WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction

/-! The face incidences select some intersections of the geometric
carrier forest. Removing the other edges preserves the distance
within each connected component. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex SimpleGraph

variable {V : Type} {F X : SimpleGraph V}

/-- Any simple path that survives restriction is the same path in the
ambient forest and therefore has the same length. -/
theorem forest_subgraph_distance (forest : F.IsAcyclic) (included : X ≤ F)
    {u v : V} (seen : X.Reachable u v) : X.dist u v = F.dist u v := by
  obtain ⟨p, len₁⟩ := seen.exists_walk_length_eq_dist
  have ambient : F.Reachable u v := ⟨p.mapLe included⟩
  obtain ⟨q, len₂⟩ := ambient.exists_walk_length_eq_dist
  have same : p.mapLe included = q :=
    congrArg Subtype.val ((forest.subsingleton_path u v).elim
      ⟨_, (p.isPath_of_length_eq_dist len₁).mapLe included⟩
      ⟨_, q.isPath_of_length_eq_dist len₂⟩)
  calc
    X.dist u v = p.length := len₁.symm
    _ = (p.mapLe included).length := (Walk.length_mapLe ..).symm
    _ = q.length := congrArg Walk.length same
    _ = F.dist u v := len₂

variable {A B : Type} {D : Distance V} {C Q M : ℕ} (d : Arrangement D A B C Q M)

/-- The carrier arrangement restricted to any two subfamilies. -/
def restrictCarriers (S : A → Prop) (T : B → Prop) :
    Arrangement D (Subtype S) (Subtype T) C Q M where
  black a := d.black a.val
  red b := d.red b.val
  black_convex a := d.black_convex a.val
  red_convex b := d.red_convex b.val
  red_inside b := d.red_inside b.val
  separated a b diff := d.separated a.val b.val (fun e => diff (Subtype.ext e))
  overlaps a b diff := d.overlaps a.val b.val (fun e => diff (Subtype.ext e))

/-- The union of one component of the selected incidence graph. -/
def selectedCluster (X : SimpleGraph (A ⊕ B)) (root : A ⊕ B) : Set V :=
  {x | ∃ v, X.Reachable root v ∧ x ∈ member d v}

/-- The union of the carriers in an actual attachment component
remains uniformly quasiconvex. The geometric result applies to the
subfamily of carriers reachable by actual attachments. -/
theorem selected_cluster_quasiconvex (X : SimpleGraph (A ⊕ B)) (included : X ≤ carrierGraph d)
    (geo : Geodesic D) (hyp : Rips.FourPoint D C) (root : A ⊕ B) :
    SetConvex D (selectedCluster d X root) (Q + 25*C) := by
  let S (a : A) := X.Reachable root (.inl a)
  let T (b : B) := X.Reachable root (.inr b)
  let r := restrictCarriers d S T
  let lift (v : A ⊕ B) (h : X.Reachable root v) : Subtype S ⊕ Subtype T :=
    match v with
    | .inl a => .inl ⟨a,h⟩
    | .inr b => .inr ⟨b,h⟩
  let lower : Subtype S ⊕ Subtype T → A ⊕ B := Sum.map Subtype.val Subtype.val
  have member_lift (v : A ⊕ B) (h : X.Reachable root v) : member r (lift v h) = member d v := by
    cases v <;> rfl
  have member_lower (v : Subtype S ⊕ Subtype T) : member r v = member d (lower v) := by
    cases v <;> rfl
  have lower_reachable (v : Subtype S ⊕ Subtype T) : X.Reachable root (lower v) := by
    cases v with
    | inl a => exact a.property
    | inr b => exact b.property
  have move {u v : A ⊕ B} (seen : X.Reachable root u) (step : X.Adj u v) :
      (carrierGraph r).Adj (lift u seen) (lift v (seen.trans step.reachable)) := by
    cases u <;> cases v <;> exact included step
  have paths {u v : A ⊕ B} (p : X.Walk u v) (seen : X.Reachable root u) :
      (carrierGraph r).Reachable (lift u seen) (lift v (seen.trans ⟨p⟩)) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons edge tail ih => exact (move seen edge).reachable.trans (ih (seen.trans edge.reachable))
  let root' := lift root (Reachable.refl root)
  have same : selectedCluster d X root = cluster r root' := by
    ext x
    constructor
    · rintro ⟨v,⟨p⟩,inside⟩
      refine ⟨lift v ⟨p⟩, paths p (Reachable.refl root), ?_⟩
      exact (member_lift v (show X.Reachable root v from ⟨p⟩)).symm ▸ inside
    · rintro ⟨v,_,inside⟩
      exact ⟨lower v,lower_reachable v,(member_lower v) ▸ inside⟩
  rw [same]
  exact cluster_quasiconvex r geo hyp root'

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.forest_subgraph_distance
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.selected_cluster_quasiconvex
