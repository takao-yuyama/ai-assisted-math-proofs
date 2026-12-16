import WNBoundaryFreeCriterion
import WNEndsRaySelection

namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Layers WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.SequenceBoundary
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

private theorem radius_eq (m:Marking ev) (x:G) : m.norm.len x=(wordDistance m).d 1 x := by
  change m.norm.len x=m.norm.len ((1:G)⁻¹*x); simp

private theorem walk_ray (m:Marking ev) (r:Ray (wordDistance m) (1:G)) {n t:Nat} (le:n≤t) :
    Reach m n (r.pt n) (r.pt t) := by
  induction t,le using Nat.le_induction with
  | base => exact .stay _ (by rw [radius_eq,r.rad])
  | succ k nk ih =>
    refine .step ih (WellNestedWordProblem.EndsEssentialTree.unit_edge m ?_) ?_
    · rw [r.iso k _ (by omega)]; omega
    · rw [radius_eq,r.rad]; omega

private theorem bridge (m:Marking ev) {x y:G} {n t d:Nat} (rad:(wordDistance m).d 1 x=t)
    (near:(wordDistance m).d x y≤d) (room:n+d ≤ t) : Reach m n x y := by
  let O := wordDistance m
  obtain ⟨a,first,last,len⟩ := OrdinaryHyperbolicity.geodesic m x y
  have good (j:Nat) (hj:j≤a.n) : n ≤ m.norm.len (a.v j) := by
    have h := O.triangle 1 (a.v j) x
    rw [O.symm (a.v j) x,←first,a.from_first j hj,first,rad] at h
    rw [radius_eq]; change n ≤ O.d 1 (a.v j); omega
  have path (j:Nat) (hj:j≤a.n) : Reach m n a.first (a.v j) := by
    induction j with
    | zero => exact .stay _ (good _ hj)
    | succ j ih =>
      refine .step (ih (by omega)) (WellNestedWordProblem.EndsEssentialTree.unit_edge m ?_) (good _ hj)
      rw [a.iso j _ (by omega) hj]; omega
  have all := path a.n le_rfl
  change Reach m n a.first a.last at all
  rwa [first,last] at all

private theorem close_reach (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p q:Boundary (wordDistance m) (1:G)) (n:Nat) (close:Close p q (n+2*C)) :
    Reach m n ((repr p).pt n) ((repr q).pt n) := by
  let O := wordDistance m
  let r := repr p; let s := repr q
  let t := n+2*C
  obtain ⟨N,stable⟩ := close
  let M := max N t
  have h := stable M M (Nat.le_max_left ..) (Nat.le_max_left ..)
  change 2*t+O.d (r.pt M) (s.pt M) ≤ O.d 1 (r.pt M)+O.d 1 (s.pt M) at h
  rw [r.rad,s.rad] at h
  have near := fellow hyp (r.seg M) (s.seg M) (r.start.trans s.start.symm) t
    (Nat.le_max_right ..) (Nat.le_max_right ..) h
  have join := bridge m (r.rad t) near (le_refl t)
  exact ((walk_ray m r (show n≤t by dsimp [t]; omega)).trans join).trans
    (walk_ray m s (show n≤t by dsimp [t]; omega)).reverse

theorem separated_of_free (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (free:MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G) : TotallySeparatedSpace (Boundary (wordDistance m) (1:G)) := by
  classical
  obtain ⟨K,tri⟩ := cfl_triads m ((TreeAdjoiningLanguages.Classification.isTAL_iff_isContextFree m).mp ((TreeAdjoiningLanguages.Classification.isTAL_iff_isVirtuallyFree m).mpr free))
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro p q ne
  have far : ∃n:Nat,3*K < (wordDistance m).d ((repr p).pt n) ((repr q).pt n) := by
    by_contra! small
    apply ne
    rw [←point_repr p,←point_repr q]
    exact Quotient.sound (s:=equivalence _ _) ⟨3*K,small⟩
  obtain ⟨n,apart⟩ := far
  let U : Set (Boundary (wordDistance m) (1:G)) := {z | Reach m n ((repr p).pt n) ((repr z).pt n)}
  have locally (z y:Boundary (wordDistance m) (1:G)) (h:Close z y (n+2*C)) : z∈U ↔ y∈U :=
    let a := close_reach m C hyp z y n h
    ⟨fun b=>b.trans a,fun b=>b.trans a.reverse⟩
  have openU : IsOpen U := fun z hz=>⟨n+2*C,fun y h=>(locally z y h).mp hz⟩
  have openC : IsOpen Uᶜ := fun z hz=>⟨n+2*C,fun y h hy=>hz ((locally z y h).mpr hy)⟩
  refine ⟨U,⟨isOpen_compl_iff.mp openC,openU⟩,Reach.stay _ (by rw [radius_eq,(repr p).rad]),?_⟩
  intro h
  exact apart.not_ge (shell_diameter m tri ((radius_eq m _).trans ((repr p).rad _))
    ((radius_eq m _).trans ((repr q).rad _)) h)

end WellNestedWordProblem.Geometry.RayBoundary

namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem free_iff_boundary (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1}) :
    (∃H:Subgroup G,H.FiniteIndex ∧ IsFreeGroup H) ↔ TotallyDisconnectedSpace (Boundary (wordDistance m) (1:G)) := by
  refine ⟨fun free=>?_,fun _=>free_of_boundary m wp⟩
  obtain ⟨C,hyp⟩ := (geometric_conclusions m wp).1
  let _ := separated_of_free m C hyp ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mpr free)
  infer_instance

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.free_iff_boundary
