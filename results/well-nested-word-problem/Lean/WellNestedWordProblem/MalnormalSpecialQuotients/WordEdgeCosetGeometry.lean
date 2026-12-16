import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseWordCrossings
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformMalnormalOverlap
import WNGeometryGeodesicThroughPieces

/-! For a tree action with one edge orbit and no inversions,
transporter sets are ordinary left cosets of the edge group.
Quasiconvexity and almost malnormality give uniform control
of simultaneous nearness to different transporter cosets. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Transverse
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))
variable (safe : WithoutInversions G X) (e : X.Dart)

include safe in
theorem edge_transporters_eq_left_coset (d : X.Dart) (x : G) (reads : x∈edgeTransporters moves e d) :
    edgeTransporters moves e d=(x*·) '' (edgeGroup G e.fst e.snd : Set G) := by
  ext h
  constructor
  · intro seen
    exact ⟨x⁻¹*h,(edge_transporter_iff_coset moves safe e d reads h).mp seen,mul_inv_cancel_left ..⟩
  · rintro ⟨g,hg,rfl⟩
    exact (edge_transporter_iff_coset moves safe e d reads (x*g)).mpr (by rwa [inv_mul_cancel_left])

include safe in
theorem uniform_quasiconvexity_of_edge_transporters (m : Marking ev) (Q : ℕ)
    (qc : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty) :
    ∀ d,SetConvex (wordDistance m) (edgeTransporters moves e d) Q := by
  intro d
  obtain ⟨x,hx⟩ := one d
  rw [edge_transporters_eq_left_coset moves safe e d x hx]
  exact translate m _ Q qc x

include safe in
theorem uniform_coarse_overlaps_of_edge_transporters (m : Marking ev) (R : ℕ)
    (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G)) :
    ∃ B,∀ d f : X.Dart,d.edge≠f.edge →
      ∀ a∈edgeTransporters moves e f,∀ b∈edgeTransporters moves e f,
        NearSet (wordDistance m) (edgeTransporters moves e d) a R →
        NearSet (wordDistance m) (edgeTransporters moves e d) b R →
        (wordDistance m).d a b≤B := by
  classical
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  let K := edgeGroup G e.fst e.snd
  let D := wordDistance m
  have iso (g x y : G) : D.d (g • x) (g • y)=D.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  have proper (x : G) (r : ℕ) : {y : G | D.d y x≤r}.Finite := by
    apply (MullerSchupp.Treewidth.finiteBall m x r).toFinset.finite_toSet.subset
    intro y hy
    apply List.mem_toFinset.mpr
    apply MullerSchupp.Treewidth.contains_ball m x y r
    exact (D.symm x y).le.trans hy
  have free (x g h : G) (eq : g • x=h • x) : g=h := mul_right_cancel eq
  have bank : HasOrbitBank K (K : Set G) := by
    refine ⟨Unit,inferInstance,fun _=>1,?_⟩
    ext g
    constructor
    · rintro ⟨_,x,rfl⟩
      change x.val*1∈K
      rw [mul_one]
      exact x.property
    · intro hg
      exact ⟨(),⟨g,hg⟩,mul_one _⟩
  obtain ⟨B,tracks⟩ := uniform_neighborhood_overlap_of_almost_malnormal_bank
    iso proper free K (K : Set G) bank R almost
  refine ⟨B,?_⟩
  intro d f distinct a ha b hb nearA nearB
  obtain ⟨x,hx⟩ := one d
  obtain ⟨y,hy⟩ := one f
  let z := x⁻¹*y
  have outside : z∉K := by
    intro inside
    have new := (edge_transporter_iff_coset moves safe e d hx y).mpr inside
    change (translateTreeDart moves y e).edge=d.edge at new
    change (translateTreeDart moves y e).edge=f.edge at hy
    exact distinct (new.symm.trans hy)
  have compare (u : G) (hu : u∈edgeTransporters moves e f)
      (near : NearSet D (edgeTransporters moves e d) u R) :
        x⁻¹ • u∈Superconvex.neighborhood D (K : Set G) R ∩ Superconvex.neighborhood D (z • (K : Set G)) R := by
    obtain ⟨c,hc,dist⟩ := near
    have inK : x⁻¹*c∈K := (edge_transporter_iff_coset moves safe e d hx c).mp hc
    have inTranslate : x⁻¹ • u∈z • (K : Set G) := by
      have k : y⁻¹*u∈K := (edge_transporter_iff_coset moves safe e f hy u).mp hu
      exact ⟨y⁻¹*u,k,by change (x⁻¹*y)*(y⁻¹*u)=x⁻¹*u;group⟩
    refine ⟨⟨x⁻¹ • c,inK,(iso x⁻¹ u c).trans_le dist⟩,
      ⟨x⁻¹ • u,inTranslate,(D.refl _).le.trans (Nat.zero_le R)⟩⟩
  have bound := tracks z outside _ (compare a ha nearA) _ (compare b hb nearB)
  rwa [iso] at bound

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.uniform_coarse_overlaps_of_edge_transporters
