import WellNestedWordProblem.CubicalGeometry.ConvexPartialComponents

/-! An arc lying in a developed chamber has a sheet at every
point. The chosen sheets lift every edge consecutively, and
are fixed by the prescribed endpoint lifts. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
variable {V U : Type} {B : Graded V} {D : Distance V}

theorem PartialChamberSheets.lift_arc_in_component (P : PartialChamberSheets B U)
    (edge : ∀ a b,B.edge a b ↔ D.d a b=1)
    (center : ∀ v : V,∃ B' : Graded V,B'.edge=B.edge ∧ B'.level v=0)
    (o : V×U) (p : Arc D) {x y : V×U} (first : p.first=x.1) (last : p.last=y.1)
    (atX : ReflTransGen P.liftedEdge o x) (atY : ReflTransGen P.liftedEdge o y)
    (points : ∀ i≤p.n,∃ s : U,ReflTransGen P.liftedEdge o (p.v i,s)) :
    ∃ loc : ℕ→V×U,
      (∀ i≤p.n,(loc i).1=p.v i ∧ ReflTransGen P.liftedEdge o (loc i)) ∧
      (∀ i<p.n,P.liftedEdge (loc i) (loc (i+1))) ∧ loc 0=x ∧ loc p.n=y := by
  have locations (i : ℕ) : ∃ z : V×U,i≤p.n → z.1=p.v i ∧ ReflTransGen P.liftedEdge o z := by
    by_cases hi : i≤p.n
    · obtain ⟨s,go⟩ := points i hi
      exact ⟨(p.v i,s),fun _=>⟨rfl,go⟩⟩
    · exact ⟨o,fun h=>(hi h).elim⟩
  choose loc reads using locations
  let S := {z : V×U // ReflTransGen P.liftedEdge o z}
  have same {a b : V×U} (ha : ReflTransGen P.liftedEdge o a) (hb : ReflTransGen P.liftedEdge o b)
      (projected : a.1=b.1) : a=b := by
    have eq : (⟨a,ha⟩ : S)=⟨b,hb⟩ := by
      apply P.developed_component_projection_injective center o
      exact projected
    exact congrArg Subtype.val eq
  refine ⟨loc,reads,?_,same (reads 0 (Nat.zero_le _)).2 atX ((reads 0 (Nat.zero_le _)).1.trans first),
    same (reads p.n le_rfl).2 atY ((reads p.n le_rfl).1.trans last)⟩
  intro i hi
  obtain ⟨a,ha⟩ := reads i hi.le
  obtain ⟨b,hb⟩ := reads (i+1) hi
  apply P.developed_component_has_induced_edges center ha hb
  rw [a,b,edge,p.iso i (i+1) (by omega) hi]
  omega

end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.PartialChamberSheets.lift_arc_in_component
