import WellNestedWordProblem.MalnormalSpecialQuotients.SubdivisionTransverseWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseDualProjection

/-! On primary vertices a transverse half-edge reads the original
edge cut. Thus the proper dual assembled over the subdivision
retains the original splitting and its actual two boundary banks. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open SimpleGraph MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Transverse WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {V : Type} {X : SimpleGraph V} (tree : X.IsTree) (o : V)
local notation "Y" => graph tree o

private theorem midpoint_eq_edge_eq (d e : X.Dart)
    (same : dartMidpoint tree o d = dartMidpoint tree o e) : d.edge = e.edge := by
  let m := dartMidpoint tree o e
  let parent := (WNPlane.TreeAction.rooted tree o).parent
  have read (a : X.Dart) (h : dartMidpoint tree o a = m) : a.edge = s(m.val, parent m.val) := by
    rcases (dart_midpoint_eq_iff tree o a m).mp h with ⟨left, right⟩ | ⟨left, right⟩
    · exact Sym2.eq_iff.mpr (.inl ⟨left.symm, right.symm⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨right.symm, left.symm⟩)
  exact (read d same).trans (read e rfl).symm

private theorem reach_after_lifting_old_cut (d : X.Dart) {x y : V}
    (near : (X.deleteEdges {d.edge}).Reachable x y) :
    ((Y).deleteEdges {(firstHalfDart tree o d).edge}).Reachable (.inl x) (.inl y) := by
  obtain ⟨p⟩ := near
  induction p with
  | nil => exact .refl _
  | @cons u v w adj tail ih =>
    obtain ⟨step, keeps⟩ := deleteEdges_adj.mp adj
    let e : X.Dart := ⟨(u, v), step⟩
    let m := dartMidpoint tree o e
    let k := dartMidpoint tree o d
    have diff : m ≠ k := fun h => keeps (Set.mem_singleton_iff.mpr (midpoint_eq_edge_eq tree o e d h))
    have halves := dart_half_edges tree o e
    have left : ((Y).deleteEdges {(firstHalfDart tree o d).edge}).Adj (.inl u) (.inr m) := by
      refine deleteEdges_adj.mpr ⟨halves.1, fun bad => ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨_, right⟩ | ⟨cross, _⟩
      · exact diff (Sum.inr_injective right)
      · cases cross
    have right : ((Y).deleteEdges {(firstHalfDart tree o d).edge}).Adj (.inr m) (.inl v) := by
      refine deleteEdges_adj.mpr ⟨halves.2, fun bad => ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨cross, _⟩ | ⟨left, _⟩
      · cases cross
      · exact diff (Sum.inr_injective left)
    exact left.reachable.trans (right.reachable.trans ih)

theorem first_half_transverse_sign_on_primary (d : X.Dart) (x : V) :
    transverseSign (firstHalfDart tree o d) (.inl x) = transverseSign d x := by
  classical
  let e := firstHalfDart tree o d
  have atFirst : transverseSign e (.inl d.fst) = true := (transverse_sign_at_endpoints (is_tree tree o) e).1
  have next : ((Y).deleteEdges {e.edge}).Adj e.snd (.inl d.snd) := by
    refine deleteEdges_adj.mpr ⟨(dart_half_edges tree o d).2, fun bad => ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨cross, _⟩ | ⟨_, read⟩
    · cases cross
    · exact d.adj.ne (Sum.inl_injective read).symm
  have atLast : transverseSign e (.inl d.snd) = false :=
    (transverse_sign_reachable e next.reachable).symm.trans (transverse_sign_at_endpoints (is_tree tree o) e).2
  by_cases first : transverseSign d x = true
  · have near : (X.deleteEdges {d.edge}).Reachable d.fst x := of_decide_eq_true first
    exact (transverse_sign_reachable e (reach_after_lifting_old_cut tree o d near)).symm.trans
      (atFirst.trans first.symm)
  · have last : transverseSign d x = false := Bool.eq_false_iff.mpr first
    have opposite : transverseSign d.symm x = true := by rw [transverse_sign_on_reverse tree d, last]; rfl
    have near : (X.deleteEdges {d.edge}).Reachable d.snd x :=
      d.edge_symm ▸ (show (X.deleteEdges {d.symm.edge}).Reachable d.symm.fst x from of_decide_eq_true opposite)
    exact (transverse_sign_reachable e (reach_after_lifting_old_cut tree o d near)).symm.trans
      (atLast.trans last.symm)

variable {G : Type} [GroupLaw G] [MulAction G V]
variable (moves : WNPlane.TreeAction.Preserves G X)

theorem original_transverse_traces_occur {s : List (Set G)} (u : V)
    (included : letI := action tree o moves
      ∀ d : (Y).Dart, transverseTrace (fun g : G => g • (Sum.inl u : Node tree o)) d ∈ orbits s) :
    ∀ d : X.Dart, transverseTrace (fun g : G => g • u) d ∈ orbits s := by
  let _ := action tree o moves
  intro d
  have eq : transverseTrace (fun g : G => g • (Sum.inl u : Node tree o))
      (firstHalfDart tree o d) = transverseTrace (fun g : G => g • u) d := by
    ext g
    change transverseSign (firstHalfDart tree o d) (g • (Sum.inl u : Node tree o)) = true ↔
      transverseSign d (g • u) = true
    rw [smul_primary tree o moves, first_half_transverse_sign_on_primary tree o d]
  exact eq ▸ included (firstHalfDart tree o d)

include tree moves in
theorem original_transverse_traces_distinct {u v : V} (edge : X.Adj u v)
    (one : ∀ x y, X.Adj x y → Cross G u v x y)
    (large : Infinite (edgeGroup G u v)) (proper : edgeGroup G u v ≠ MulAction.stabilizer G v)
    (apart : ∀ g : G, Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G u v) :
    Function.Injective (transverseTrace (X:=X) (fun g : G => g • u)) := by
  intro d e same
  apply single_edge_transverse_signs_on_orbit tree moves edge one large proper apart
  funext x
  obtain ⟨g, atX⟩ := x.property
  change transverseSign d x.val = transverseSign e x.val
  rw [←atX]
  apply Bool.eq_iff_iff.mpr
  exact Set.ext_iff.mp same g

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.first_half_transverse_sign_on_primary
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.original_transverse_traces_occur
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.original_transverse_traces_distinct
