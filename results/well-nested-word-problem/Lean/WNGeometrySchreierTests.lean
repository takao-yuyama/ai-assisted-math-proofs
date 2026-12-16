import WNGeometrySchreierDirections

/-! On a compact subset away from the cut pair the two open sides are
uniformly distinguished by finite Gromov depth. Bounded changes of a
coset representative preserve these tests sufficiently far out. -/
namespace WellNestedWordProblem.Geometry.Schreier
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Walls.Product Set Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem uniform_sides (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p q:Boundary (wordDistance m) (1:G)} (S:BoundarySides p q) {D:Set _}
    (compact:IsCompact D) (inside:D⊆({p,q}:Set _)ᶜ) :
    ∃k:Nat,∀u∈D,∀v,Close u v k → (u∈S.left ↔ v∈S.left) := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  have each (x:D) : ∃k:Nat,∀v:X,Close x.val v k → (x.val∈S.left ↔ v∈S.left) := by
    have belongs : x.val∈S.left∪S.right := S.cover ▸ inside x.property
    rcases belongs with l|r
    · obtain ⟨k,all⟩ := S.openLeft x.val l
      exact ⟨k,fun v h=>⟨fun _=>all v h,fun _=>l⟩⟩
    · obtain ⟨k,all⟩ := S.openRight x.val r
      exact ⟨k,fun v h=>⟨fun bad=>False.elim (Set.disjoint_left.mp S.disjoint bad r),
        fun bad=>False.elim (Set.disjoint_left.mp S.disjoint bad (all v h))⟩⟩
  choose j test using each
  let patch (x:D) := interior {z:X | Close x.val z (j x+C)}
  have cover : D ⊆ ⋃x:D,patch x := fun u hu=>mem_iUnion.mpr
    ⟨⟨u,hu⟩,mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp u _)⟩
  obtain ⟨s,covers⟩ := compact.elim_finite_subcover patch (fun _=>isOpen_interior) cover
  refine ⟨s.sup j+C,?_⟩; intro u hu v conn
  obtain ⟨x,mem,near⟩ := mem_iUnion₂.mp (covers hu)
  have lead : Close x.val u (j x+C) := (show u∈{z:X | Close x.val z (j x+C)} from interior_subset near)
  have follow := both_comp C hyp 1 (j x) lead (both_mono (Nat.add_le_add_right (Finset.le_sup mem) C) conn)
  exact (test x u (both_mono (Nat.le_add_right ..) lead)).symm.trans (test x v follow)

theorem translated_checkpoint (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (h x y:G) (p q:Boundary (wordDistance m) (1:G)) (B E Q k:Nat)
    (bounded:(wordDistance m).d 1 h≤B) (edge:(wordDistance m).d x (h*y)≤E)
    (visibleX:(wordDistance m).d x ((repr p).pt ((wordDistance m).d 1 x))≤Q)
    (visibleY:(wordDistance m).d y ((repr q).pt ((wordDistance m).d 1 y))≤Q)
    (deep:k+(2*Q+2*E+4*B+3*C)≤(wordDistance m).d 1 x) : Close p (move m C hyp h q) k := by
  let O := wordDistance m; let a := O.d 1 x; let b := O.d 1 y; let H:=O.d 1 h
  let r := repr p; let s := repr q; let t := repr (move m C hyp h q)
  have tr : O.d h (h*y)=b := by simpa [b] using translated m h 1 y
  have one := O.triangle 1 h (h*y)
  have two := O.triangle 1 (h*y) x
  have three := O.triangle h x (h*y)
  have four := O.triangle h 1 x
  rw [tr] at one three; rw [O.symm (h*y) x] at two; rw [O.symm h 1] at four
  change H≤B at bounded; change O.d x (h*y)≤E at edge
  change a≤O.d 1 (h*y)+O.d x (h*y) at two
  change O.d 1 (h*y)≤H+b at one
  change O.d h x≤H+a at four
  have clock : O.d (t.pt b) (t.pt a)≤B+E := by
    rcases Nat.le_total a b with le|le
    · rw [O.symm,t.iso _ _ le]; omega
    · rw [t.iso _ _ le]; omega
  have xnear : O.d (r.pt a) x≤Q := by rw [O.symm]; exact visibleX
  have ynear : O.d (h*y) (h*s.pt b)≤Q := by rw [translated m h y (s.pt b)]; exact visibleY
  have track : O.d (h*s.pt b) (t.pt b)≤3*H+3*C := by rw [O.symm]; exact moved_track m C hyp h q b
  have d₁ := O.triangle (r.pt a) x (h*y)
  have d₂ := O.triangle (r.pt a) (h*y) (h*s.pt b)
  have d₃ := O.triangle (r.pt a) (h*s.pt b) (t.pt b)
  have d₄ := O.triangle (r.pt a) (t.pt b) (t.pt a)
  exact checkpoint r t a (2*Q+2*E+4*B+3*C) k (by change O.d (r.pt a) (t.pt a)≤_; omega) deep

#print axioms translated_checkpoint
end WellNestedWordProblem.Geometry.Schreier
