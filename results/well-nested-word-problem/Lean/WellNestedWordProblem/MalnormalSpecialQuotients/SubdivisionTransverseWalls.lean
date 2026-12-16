import WellNestedWordProblem.MalnormalSpecialQuotients.BarycentricWallQuasiconvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.ProperJoinedQuasiconvexWallDual

/-! The halves of oriented original edges give all transverse
walls of the subdivision, with the original edge stabilizers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {V G T : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {ev : T→G}
variable (tree : X.IsTree) (o : V) (moves : WNPlane.TreeAction.Preserves G X)

def firstHalfDart (d : X.Dart) : (graph tree o).Dart :=
  ⟨(.inl d.fst,.inr (dartMidpoint tree o d)),(dart_half_edges tree o d).1⟩

theorem subdivision_types :
    letI := action tree o moves
    ∀ (g : G) v,¬(graph tree o).Adj v (g • v) := by
  let _ := action tree o moves
  intro g v adjacent
  cases v with
  | inl v =>
    rw [smul_primary tree o moves] at adjacent
    obtain ⟨m,eq⟩ := goes_to_midpoint tree o v adjacent
    cases eq
  | inr m =>
    rw [smul_midpoint tree o moves] at adjacent
    obtain ⟨v,eq⟩ := goes_to_primary tree o m adjacent
    cases eq

theorem subdivision_action_isometric :
    letI := action tree o moves
    ∀ (g : G) (x y : Node tree o),(graph tree o).dist (g • x) (g • y)=(graph tree o).dist x y :=
  WellNestedWordProblem.Geometry.TreeSplitting.distance_invariant (MullerSchupp.GroupTreeSubdivision.subdivide (WNPlane.TreeAction.action tree o moves))

theorem first_half_dart_equivariant (g : G) (d : X.Dart) :
    letI := action tree o moves
    firstHalfDart tree o (translateTreeDart moves g d)=
      translateTreeDart (preserves tree o moves) g (firstHalfDart tree o d) := by
  let _ := action tree o moves
  apply Dart.ext
  exact Prod.ext rfl (dart_midpoint_natural tree o moves g d)

private theorem first_half_dart_of_primary_initial
    (d : (graph tree o).Dart) {x : V} (atX : d.fst=Sum.inl x) :
    ∃ a : X.Dart,d=firstHalfDart tree o a := by
  have adj : (graph tree o).Adj (.inl x) d.snd := atX ▸ d.adj
  obtain ⟨w,atW⟩ := goes_to_midpoint tree o x adj
  have step : (graph tree o).Adj (.inl x) (.inr w) := atW ▸ adj
  let D := WNPlane.TreeAction.rooted tree o
  have edge : X.Adj w.val (D.parent w.val) :=
    (WNPlane.TreeAction.adjacency tree o _ _).mp (.inl ⟨w.property,rfl⟩)
  rcases (adjacent_primary_midpoint tree o).mp step with at_|at_
  · let a : X.Dart := ⟨(w.val,D.parent w.val),edge⟩
    have eq : dartMidpoint tree o a=w := (dart_midpoint_eq_iff tree o a w).mpr (.inl ⟨rfl,rfl⟩)
    exact ⟨a,Dart.ext _ _ (Prod.ext (atX.trans (congrArg Sum.inl at_)) (atW.trans (congrArg Sum.inr eq.symm)))⟩
  · let a : X.Dart := ⟨(D.parent w.val,w.val),edge.symm⟩
    have eq : dartMidpoint tree o a=w := (dart_midpoint_eq_iff tree o a w).mpr (.inr ⟨rfl,rfl⟩)
    exact ⟨a,Dart.ext _ _ (Prod.ext (atX.trans (congrArg Sum.inl at_)) (atW.trans (congrArg Sum.inr eq.symm)))⟩

theorem subdivision_darts_are_halves (d : (graph tree o).Dart) :
    ∃ a : X.Dart,d=firstHalfDart tree o a ∨ d=(firstHalfDart tree o a).symm := by
  cases eq : d.fst with
  | inl x =>
    obtain ⟨a,hit⟩ := first_half_dart_of_primary_initial tree o d eq
    exact ⟨a,.inl hit⟩
  | inr w =>
    obtain ⟨x,hx⟩ := goes_to_primary tree o w (eq ▸ d.adj)
    obtain ⟨a,hit⟩ := first_half_dart_of_primary_initial tree o d.symm hx
    exact ⟨a,.inr (by simpa only [Dart.symm_symm] using congrArg Dart.symm hit)⟩

theorem first_half_dart_stabilizer (safe : WithoutInversions G X) (a : X.Dart) :
    letI := action tree o moves
    edgeGroup G (firstHalfDart tree o a).fst (firstHalfDart tree o a).snd=edgeGroup G a.fst a.snd := by
  let _ := action tree o moves
  have exactMid := stabilizer_of_midpoint tree o moves safe a
  change MulAction.stabilizer G (Sum.inl (β:=Midpoint tree o) a.fst)⊓
    MulAction.stabilizer G (Sum.inr (α:=V) (dartMidpoint tree o a))=_
  rw [exactMid,inf_eq_right.mpr]
  intro g belongs
  exact congrArg Sum.inl belongs.1

def halfDartRepresentatives (a : X.Dart) : List (graph tree o).Dart :=
  [firstHalfDart tree o a,firstHalfDart tree o a.symm,
    (firstHalfDart tree o a).symm,(firstHalfDart tree o a.symm).symm]

theorem subdivision_darts_have_four_representatives (a : X.Dart)
    (one : ∀ x y,X.Adj x y → Cross G a.fst a.snd x y) :
    letI := action tree o moves
    ∀ d : (graph tree o).Dart,∃ e∈halfDartRepresentatives tree o a,∃ g : G,
      d=translateTreeDart (preserves tree o moves) g e := by
  let _ := action tree o moves
  intro d
  obtain ⟨b,known|known⟩ := subdivision_darts_are_halves tree o d
  · obtain ⟨c,listed,g,eq⟩ := one_edge_list_covers_darts moves a one b
    refine ⟨firstHalfDart tree o c,?_,g,known.trans ((congrArg (firstHalfDart tree o) eq).trans
      (first_half_dart_equivariant tree o moves g c))⟩
    rcases List.mem_cons.mp listed with rfl|other
    · exact List.mem_cons_self ..
    · obtain rfl := List.mem_singleton.mp other
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · obtain ⟨c,listed,g,eq⟩ := one_edge_list_covers_darts moves a one b
    refine ⟨(firstHalfDart tree o c).symm,?_,g,known.trans
      (congrArg Dart.symm ((congrArg (firstHalfDart tree o) eq).trans (first_half_dart_equivariant tree o moves g c)))⟩
    rcases List.mem_cons.mp listed with rfl|other
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · obtain rfl := List.mem_singleton.mp other
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.first_half_dart_stabilizer
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.subdivision_darts_have_four_representatives
