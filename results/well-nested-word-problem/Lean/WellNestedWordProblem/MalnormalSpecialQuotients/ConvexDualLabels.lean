import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexDualContactCovers

/-! In a convex chamber, the orbits of the walls that occur
give the labels of a finite Salvetti model. A crossing
recorded in the cover fills a square in the chamber itself. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.CubicalGeometry.WallColoring
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)} {S : Set (Vertices seeds)}
local instance instMulActionOrientedWalls_wNMSQTConvexDualLabels : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
variable {H : Subgroup A} (N : Subgroup H)

abbrev ChamberWallQuotient := Orbit N (OrientedWalls seeds)

def ChamberLabels := {q : ChamberWallQuotient (seeds:=seeds) N //
  ∃ x y : S, ∃ e : chamberAdj x y, point N (edgeWall e)=q}

def chamberWallLabel {x y : S} (e : chamberAdj x y) : ChamberLabels (S:=S) N :=
  ⟨point N (edgeWall e),x,y,e,rfl⟩

theorem reverse_edge_wall {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
    edgeWall e.symm=oppositeWall (edgeWall e) :=
  Subtype.ext (discarded_of_reverse e)

private def flipQuotient : ChamberWallQuotient (seeds:=seeds) N → ChamberWallQuotient (seeds:=seeds) N :=
  Quotient.map oppositeWall (fun x y ⟨k,eq⟩ => ⟨k,by
    change k.val.val • oppositeWall y=oppositeWall x
    rw [←opposite_wall_move]
    exact congrArg oppositeWall eq⟩)

def flipChamberLabel (q : ChamberLabels (S:=S) N) : ChamberLabels (S:=S) N :=
  ⟨flipQuotient N q.val,by
    obtain ⟨x,y,e,he⟩ := q.property
    exact ⟨y,x,e.symm,by rw [reverse_edge_wall,←he];rfl⟩⟩

theorem flip_chamber_label_twice : Function.Involutive (flipChamberLabel (S:=S) N) := by
  intro q
  obtain ⟨x,y,e,read⟩ := q.property
  apply Subtype.ext
  change flipQuotient N (flipQuotient N q.val)=q.val
  rw [←read]
  exact congrArg (point N) (opposite_wall_twice (edgeWall e))

theorem chamber_label_of_reverse {x y : S} (e : chamberAdj x y) :
    chamberWallLabel N (x:=y) (y:=x) e.symm=flipChamberLabel N (chamberWallLabel N e) := by
  apply Subtype.ext
  change point N (edgeWall e.symm)=point N (oppositeWall (edgeWall e))
  rw [reverse_edge_wall]

theorem chamber_pair_single_moves {u v : OrientedWalls seeds} (h : point N u=point N v) :
    ∃ k : N,k • u=v :=
  Quotient.exact h.symm

theorem same_pair_of_readings {p q : OrientedWalls seeds × OrientedWalls seeds}
    (left : point N p.1=point N q.1) (right : point N p.2=point N q.2) :
    SamePairOver N p q := by
  obtain ⟨g,hg⟩ := chamber_pair_single_moves N left
  obtain ⟨h,hh⟩ := chamber_pair_single_moves N right
  change g.val • p.1=q.1 at hg
  change h.val • p.2=q.2 at hh
  exact ⟨1,⟨g.val,g.property,by simpa only [mul_one] using hg⟩,
    ⟨h.val,h.property,by simpa only [mul_one] using hh⟩⟩

def unorientedChamberLabel {x y : S} (e : chamberAdj x y) : Sym2 (ChamberLabels (S:=S) N) :=
  s(chamberWallLabel N e,flipChamberLabel N (chamberWallLabel N e))

theorem flip_label_detected {x y u v : S} (e : chamberAdj x y) (f : chamberAdj u v)
    (same : unorientedChamberLabel N e=unorientedChamberLabel N f) :
    ∃ b : Bool,point N (flavouredWall (edgeWall e) b)=point N (edgeWall f) := by
  rcases Sym2.eq_iff.mp same with h|h
  · exact ⟨false,congrArg Subtype.val h.1⟩
  · exact ⟨true,congrArg Subtype.val h.2⟩

theorem chamber_label_no_reversal (cover : ChamberContactCover (S:=S) H N) :
    ∀ q : ChamberLabels (S:=S) N, flipChamberLabel N q≠q := by
  rintro ⟨q,⟨x,y,e,rfl⟩⟩ bad
  have eq := congrArg Subtype.val bad
  change point N (oppositeWall (edgeWall e))=point N (edgeWall e) at eq
  have agree : SamePairOver N (chamberWallPair e e (false,false)) (chamberWallPair e e (false,true)) :=
    same_pair_of_readings N rfl eq.symm
  exact opposite_wall_ne (edgeWall e) (((cover.equality e e e e _ _ agree).mp rfl).symm)

theorem chamber_directions_distinct (cover : ChamberContactCover (S:=S) H N)
    {x y z : S} (xy : chamberAdj x y) (xz : chamberAdj x z) (distinct : y≠z) :
    unorientedChamberLabel N xy≠unorientedChamberLabel N xz := by
  intro bad
  obtain ⟨b,trace⟩ := flip_label_detected N xz xy bad.symm
  have agree : SamePairOver N (chamberWallPair xy xy (false,false)) (chamberWallPair xy xz (false,b)) :=
    same_pair_of_readings N rfl trace.symm
  exact distinct_corner_wall_reads
    ⟨x.val,y.val,z.val,xy,xz⟩ (fun eq=>distinct (Subtype.ext eq)) b
    ((cover.equality xy xy xy xz _ _ agree).mp rfl)

theorem unoriented_chamber_label_of_reverse {x y : S} (e : chamberAdj x y) :
    unorientedChamberLabel N (x:=y) (y:=x) e.symm=unorientedChamberLabel N e := by
  unfold unorientedChamberLabel
  rw [chamber_label_of_reverse N e,flip_chamber_label_twice N]
  exact Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)

theorem chamber_wall_labels_finite (disc : Discrete seeds)
    (keeps : ∀ (h : H) {x : Vertices seeds}, x ∈ S →
      @SMul.smul A (Vertices seeds) (vertexAction disc).toSMul h.val x ∈ S)
    (degree : ∀ x : S, Finite {y : S // chamberAdj x y})
    (compact : letI := dualSubsetAction disc H keeps; Finite (Orbit N S)) :
    Finite (ChamberLabels (S:=S) N) := by
  let _ := vertexAction disc
  let _ := dualSubsetAction disc H keeps
  let _ : Finite (Orbit N S) := compact
  let base (i : Orbit N S) : S := i.out
  let Port := Σ i : Orbit N S,{v : S // chamberAdj (base i) v}
  let _ (i : Orbit N S) : Finite {v : S // chamberAdj (base i) v} := degree (base i)
  let label (p : Port) := chamberWallLabel N p.2.property
  apply Finite.of_surjective label
  rintro ⟨q,x,y,e,rfl⟩
  have same : point N (base (point N x))=point N x := (point N x).out_eq
  obtain ⟨h,toBase⟩ := Quotient.exact same
  have move : chamberAdj (base (point N x)) (h • y) := by
    rw [←toBase]
    exact translate_edge h.val.val e
  refine ⟨⟨point N x,⟨h • y,move⟩⟩,Subtype.ext ?_⟩
  have reads : edgeWall move=h • edgeWall e := by
    have translated := edge_wall_through_translation disc h.val.val e
    change edgeWall move=h.val.val • edgeWall e
    rw [←translated]
    exact edge_wall_of_equal_endpoints move (translate_edge h.val.val e)
      (congrArg Subtype.val toBase).symm rfl
  change point N (edgeWall move)=point N (edgeWall e)
  rw [reads]
  exact orbit_move h _

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.chamber_directions_distinct
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.chamber_wall_labels_finite
