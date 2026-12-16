import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexDualGrading
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallPairTests

/-! Wall-pair tests for a chamber use its own finite list of
corners. The acting subgroup need only have finitely many
orbits in the chamber. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.CubicalGeometry.WallColoring
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
variable (disc : Discrete seeds) {S : Set (Vertices seeds)} (H : Subgroup A)

local instance instMulActionOrientedWalls_wNMSQTConvexDualContactCovers : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

abbrev chamberAdj (x y : S) : Prop := (dualGraph seeds).Adj x.val.val y.val.val

@[instance_reducible] def dualSubsetAction
    (keeps : letI := vertexAction disc; ∀ (h : H) {x : Vertices seeds}, x ∈ S → h.val • x ∈ S) :
    MulAction H S := by
  let _ := vertexAction disc
  exact {
    smul h x := ⟨h.val • x.val, keeps h x.property⟩
    one_smul x := Subtype.ext (one_smul A x.val)
    mul_smul g h x := Subtype.ext (mul_smul g.val h.val x.val) }

def chamberWallPair {x y z : S} (xy : chamberAdj x y) (xz : chamberAdj x z)
    (bits : Bool × Bool) : OrientedWalls seeds × OrientedWalls seeds :=
  (flavouredWall (edgeWall xy) bits.1, flavouredWall (edgeWall xz) bits.2)

variable (keeps : letI := vertexAction disc; ∀ (h : H) {x : Vertices seeds}, x ∈ S → h.val • x ∈ S)

include disc keeps in
theorem chamber_wall_pair_moves (h : H) {x y z : S} (xy : chamberAdj x y) (xz : chamberAdj x z)
    (bits : Bool × Bool) :
    letI := dualSubsetAction disc H keeps
    chamberWallPair (x := h • x) (y := h • y) (z := h • z)
      (translate_edge h.val xy) (translate_edge h.val xz) bits
      = h • chamberWallPair xy xz bits := by
  let _ := dualSubsetAction disc H keeps
  apply Prod.ext
  · exact (congrArg (fun w => flavouredWall w bits.1) (edge_wall_through_translation disc h.val xy)).trans
      (flavoured_wall_natural _ _ _)
  · exact (congrArg (fun w => flavouredWall w bits.2) (edge_wall_through_translation disc h.val xz)).trans
      (flavoured_wall_natural _ _ _)

theorem edge_wall_of_equal_endpoints {x y u v : Vertices seeds}
    (xy : (dualGraph seeds).Adj x.val y.val) (uv : (dualGraph seeds).Adj u.val v.val)
    (source : x=u) (target : y=v) : edgeWall xy=edgeWall uv := by
  subst u
  subst v
  rfl

include disc keeps in
theorem chamber_has_finite_corner_pairs {I : Type} [Finite I] (roots : I → S)
    (hit : letI := dualSubsetAction disc H keeps; ∀ x : S, ∃ (i : I) (h : H), h • x = roots i)
    (degree : ∀ x : S, Finite {y : S // chamberAdj x y}) :
    ∃ (J : Type) (_ : Finite J) (pairs : J → OrientedWalls seeds × OrientedWalls seeds),
      ∀ {x y z : S} (xy : chamberAdj x y) (xz : chamberAdj x z) (bits : Bool × Bool),
        ∃ (j : J) (h : H), chamberWallPair xy xz bits = h • pairs j := by
  let _ := dualSubsetAction disc H keeps
  let Arm (i : I) := {y : S // chamberAdj (roots i) y}
  let _ (i : I) : Finite (Arm i) := degree (roots i)
  let J := Σ i : I, (Arm i × Arm i) × (Bool × Bool)
  let chart (p : J) := chamberWallPair p.2.1.1.property p.2.1.2.property p.2.2
  refine ⟨J,inferInstance,chart,?_⟩
  intro x y z xy xz bits
  obtain ⟨i,h,atRoot⟩ := hit x
  let p : Arm i := ⟨h • y,atRoot ▸ (show chamberAdj (h • x) (h • y) from translate_edge h.val xy)⟩
  let q : Arm i := ⟨h • z,atRoot ▸ (show chamberAdj (h • x) (h • z) from translate_edge h.val xz)⟩
  refine ⟨⟨i,(p,q),bits⟩,h⁻¹,?_⟩
  have read : chart ⟨i,(p,q),bits⟩=h • chamberWallPair xy xz bits := by
    have reads := chamber_wall_pair_moves disc H keeps h xy xz bits
    have first := edge_wall_of_equal_endpoints p.property (translate_edge h.val xy)
      (congrArg Subtype.val atRoot.symm) rfl
    have last := edge_wall_of_equal_endpoints q.property (translate_edge h.val xz)
      (congrArg Subtype.val atRoot.symm) rfl
    unfold chamberWallPair at reads
    unfold chart chamberWallPair
    exact (Prod.ext (congrArg (fun w => flavouredWall w bits.1) first)
      (congrArg (fun w => flavouredWall w bits.2) last)).trans reads
  change _=h⁻¹ • chart ⟨i,(p,q),bits⟩
  rw [read,inv_smul_smul]

/-- Agreement of two oriented wall-pair tests on the cover
preserves square completion and distinct incident directions. -/
structure ChamberContactCover (N : Subgroup H) : Prop where
  equality : ∀ {x y z u v w : S} (xy : chamberAdj x y) (xz : chamberAdj x z)
    (uv : chamberAdj u v) (uw : chamberAdj u w) (bits flips : Bool × Bool),
    SamePairOver N (chamberWallPair xy xz bits) (chamberWallPair uv uw flips) →
      ((chamberWallPair xy xz bits).1 = (chamberWallPair xy xz bits).2 ↔
        (chamberWallPair uv uw flips).1 = (chamberWallPair uv uw flips).2)
  crossing : ∀ {x y z u v w : S} (xy : chamberAdj x y) (xz : chamberAdj x z)
    (uv : chamberAdj u v) (uw : chamberAdj u w) (bits flips : Bool × Bool),
    SamePairOver N (chamberWallPair xy xz bits) (chamberWallPair uv uw flips) →
      (WallCrosses (chamberWallPair xy xz bits).1 (chamberWallPair xy xz bits).2 ↔
        WallCrosses (chamberWallPair uv uw flips).1 (chamberWallPair uv uw flips).2)

include disc keeps in
theorem chamber_has_contact_cover {I : Type} [Finite I] (roots : I → S)
    (hit : letI := dualSubsetAction disc H keeps; ∀ x : S, ∃ (i : I) (h : H), h • x = roots i)
    (degree : ∀ x : S, Finite {y : S // chamberAdj x y})
    (given : FiniteIndexNormalSubgroup H)
    (sep : ∀ u v : OrientedWalls seeds, SubsetSeparable
      ((MulAction.stabilizer H u : Set H) * (MulAction.stabilizer H v : Set H))) :
    ∃ N : FiniteIndexNormalSubgroup H, N.toSubgroup ≤ given.toSubgroup ∧
      ChamberContactCover (S:=S) H N.toSubgroup := by
  obtain ⟨J,fin,pairs,reads⟩ := chamber_has_finite_corner_pairs disc H keeps roots hit degree
  let _ : Finite J := fin
  let EqPairs (p : OrientedWalls seeds × OrientedWalls seeds) := p.1=p.2
  let CrossPairs (p : OrientedWalls seeds × OrientedWalls seeds) := WallCrosses p.1 p.2
  have eqMove (h : H) (p : OrientedWalls seeds × OrientedWalls seeds) :
      EqPairs (h • p) ↔ EqPairs p :=
    (MulAction.injective h).eq_iff
  have crossMove (h : H) (p : OrientedWalls seeds × OrientedWalls seeds) :
      CrossPairs (h • p) ↔ CrossPairs p :=
    wall_crosses_shift h.val p.1 p.2
  obtain ⟨K,below,eqTests⟩ := finite_cover_preserves_pair_test pairs EqPairs eqMove given
    (fun i => sep (pairs i).1 (pairs i).2)
  obtain ⟨N,deeper,crossTests⟩ := finite_cover_preserves_pair_test pairs CrossPairs crossMove K
    (fun i => sep (pairs i).1 (pairs i).2)
  refine ⟨N,deeper.trans below,⟨?_,?_⟩⟩
  · intro x y z u v w xy xz uv uw bits flips same
    obtain ⟨i,g,left⟩ := reads xy xz bits
    obtain ⟨j,h,right⟩ := reads uv uw flips
    change EqPairs _ ↔ EqPairs _
    rw [left,right]
    exact (eqMove g _).trans ((eqTests i j g h ((left ▸ right ▸ same).refine deeper)).trans (eqMove h _).symm)
  · intro x y z u v w xy xz uv uw bits flips same
    obtain ⟨i,g,left⟩ := reads xy xz bits
    obtain ⟨j,h,right⟩ := reads uv uw flips
    change CrossPairs _ ↔ CrossPairs _
    rw [left,right]
    exact (crossMove g _).trans ((crossTests i j g h (left ▸ right ▸ same)).trans (crossMove h _).symm)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.chamber_has_contact_cover
