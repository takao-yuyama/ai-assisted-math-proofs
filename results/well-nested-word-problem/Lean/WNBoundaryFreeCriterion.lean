import WNBoundaryClopenCuts
import WNGrammarHyperbolicity
import WNFreeIndex

namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.Layers WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

/-- Total disconnectedness of the whole ordinary boundary yields a
uniform ball met by every detour around the origin on a word geodesic. -/
theorem line_bottleneck (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    [TotallyDisconnectedSpace (Boundary (wordDistance m) (1:G))] : ∃B,LineBottleneck m B := by
  classical
  let O := wordDistance m
  obtain ⟨K,cut⟩ := uniform_clopen_cuts m C hyp (2*C+1)
  let B := K+8*C+2
  refine ⟨B,?_⟩
  intro line edge geo path
  let shift (x:G) := (line 0)⁻¹*x
  have isom (a b:G) : O.d (shift a) (shift b)=O.d a b :=
    MullerSchupp.CenterGeometry.dist_translate m.norm _ _ _
  have base : shift (line 0)=1 := inv_mul_cancel _
  let r : Ray O (1:G) := {
    pt n := shift (line (n:Int))
    start := base
    iso i j le := by
      rw [isom]; change MullerSchupp.CenterGeometry.dist m.norm _ _ = _
      rw [geo]; omega }
  let s : Ray O (1:G) := {
    pt n := shift (line (-(n:Int)))
    start := by simpa using base
    iso i j le := by
      rw [isom]; change MullerSchupp.CenterGeometry.dist m.norm _ _ = _
      rw [geo]; omega }
  have opposite (n:Nat) : O.d (r.pt n) (s.pt n)=n+n := by
    change O.d (shift _) (shift _) = _
    rw [isom]; change MullerSchupp.CenterGeometry.dist m.norm _ _ = _
    rw [geo]; omega
  obtain ⟨U,hr,hs,uniform⟩ := cut _ _ (opposite_not_close C hyp r s opposite)
  have unb : Unbounded m := fun n=>⟨r.pt n,(r.rad n).ge⟩
  choose p near using visual m C hyp unb
  let t := B+1
  have colour (a:Ray O (1:G)) : point a∈U ↔ p (a.pt t)∈U := by
    apply uniform
    have approx := near (a.pt t)
    rw [a.rad] at approx
    have corr := uniform_same C hyp (repr (point a)) a (Quotient.exact (s:=equivalence O 1) (point_repr _)) t
    change O.d ((repr (point a)).pt t) (a.pt t) ≤ 2*C at corr
    change O.d (a.pt t) ((repr (p (a.pt t))).pt t) ≤ 4*C at approx
    exact checkpoint _ _ t (6*C) K ((O.triangle _ (a.pt t) _).trans (by omega)) (by dsimp [t,B]; omega)
  have mapEdge {x y:G} (e:Edge ev x y) : Edge ev (shift x) (shift y) := by
    obtain ⟨a,eq⟩ := e
    exact ⟨a,by change shift y=shift x*ev a; rw [eq]; exact (mul_assoc ..).symm⟩
  have steady {x y:G} (path:WalkIn (Edge ev) (fun z=>B < MullerSchupp.CenterGeometry.dist m.norm (line 0) z) x y) :
      p (shift x)∈U ↔ p (shift y)∈U := by
    induction path with
    | nil => exact Iff.rfl
    | snoc walk e _ ih =>
      apply ih.trans
      apply visual_adj m C K U uniform p near _ _ (mapEdge e)
      rw [←base,isom]; exact walk.last.le
  exact hs ((colour s).mpr ((steady path).mp ((colour r).mp hr)))

theorem free_of_disconnected_boundary (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    [TotallyDisconnectedSpace (Boundary (wordDistance m) (1:G))] : MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G := by
  obtain ⟨B,block⟩ := line_bottleneck m C hyp
  exact virtually_free_of_line_bottleneck m block

end WellNestedWordProblem.Geometry.RayBoundary

namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem free_of_boundary (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    [TotallyDisconnectedSpace (Boundary (wordDistance m) (1:G))] : ∃H:Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  obtain ⟨C,hyp⟩ := (geometric_conclusions m wp).1
  exact (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp (free_of_disconnected_boundary m C hyp)

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.free_of_boundary
