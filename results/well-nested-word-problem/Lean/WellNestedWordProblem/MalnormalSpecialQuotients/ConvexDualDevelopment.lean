import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexDualLabels

/-! The signed labels of a convex chamber develop its finite
quotient back to the chamber. The development preserves every
labelled edge and the action of the covering subgroup. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)} {S : Set (Vertices seeds)}
variable {H : Subgroup A} (N : Subgroup H)
local instance instMulActionOrientedWalls_wNMSQTConvexDualDevelopment : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
local notation "L" => Sym2 (ChamberLabels (S:=S) N)

def chamberCommutes (a b : L) : Prop :=
  ∃ (x y z w : S) (xy : chamberAdj x y) (xz : chamberAdj x z)
    (_ : chamberAdj y w) (_ : chamberAdj z w), y≠z ∧ x≠w ∧
    unorientedChamberLabel N xy=a ∧ unorientedChamberLabel N xz=b

theorem chamber_commutes_symm (a b : L) (h : chamberCommutes N a b) : chamberCommutes N b a := by
  obtain ⟨x,y,z,w,xy,xz,yw,zw,ne,diag,eq₁,eq₂⟩ := h
  exact ⟨x,z,y,w,xz,xy,zw,yw,ne.symm,diag,eq₂,eq₁⟩

theorem chamber_commutes_irrefl (cover : ChamberContactCover (S:=S) H N) (a : L) :
    ¬ chamberCommutes N a a := by
  rintro ⟨x,y,z,w,xy,xz,yw,zw,ne,diag,eq₁,eq₂⟩
  exact chamber_directions_distinct N cover xy xz ne (eq₁.trans eq₂.symm)

variable (cover : ChamberContactCover (S:=S) H N)
variable (cv : Convex (regionDistance (principal seeds 1)) S)
variable [Finite (ChamberLabels (S:=S) N)]

def chamberSign {x y : S} (e : chamberAdj x y) : Bool :=
  quotientWallSign (flipChamberLabel (S:=S) N) (chamberWallLabel N e)

include cover in
theorem chamber_sign_of_reverse {x y : S} (e : chamberAdj x y) :
    chamberSign N (x:=y) (y:=x) e.symm = !(chamberSign N e) := by
  unfold chamberSign
  rw [chamber_label_of_reverse N e]
  exact quotientWallSign_opposite _ (flip_chamber_label_twice N) (chamber_label_no_reversal N cover) _

def signedChamberEdge (a : L) (b : Bool) (x y : S) : Prop :=
  ∃ e : chamberAdj x y, unorientedChamberLabel N e = a ∧ chamberSign N e = b

include cover in
theorem reverse_signed_chamber_edge {a : L} {b : Bool} {x y : S} (e : signedChamberEdge N a b x y) :
    signedChamberEdge N a (!b) y x := by
  obtain ⟨e,label,bit⟩ := e
  exact ⟨e.symm,(unoriented_chamber_label_of_reverse N e).trans label,
    (chamber_sign_of_reverse N cover e).trans (congrArg Bool.not bit)⟩

include cover cv in
theorem chamber_commuting_corner {a b : L} (ab : chamberCommutes N a b) {s t : Bool} {x y z : S}
    (e : signedChamberEdge N a s x y) (f : signedChamberEdge N b t x z) :
    ∃ w : S, signedChamberEdge N b t y w ∧ signedChamberEdge N a s z w := by
  obtain ⟨xy,lab,bit⟩ := e
  obtain ⟨xz,lab',bit'⟩ := f
  obtain ⟨u,v,w,j,uv,uw,vj,wj,ne,diag,ha,hb⟩ := ab
  obtain ⟨i,left⟩ := flip_label_detected N uv xy (ha.trans lab.symm)
  obtain ⟨k,right⟩ := flip_label_detected N uw xz (hb.trans lab'.symm)
  have same : SamePairOver N (chamberWallPair uv uw (i,k)) (chamberWallPair xy xz (false,false)) :=
    same_pair_of_readings N left right
  have cross : WallCrosses (edgeWall xy) (edgeWall xz) := by
    apply (cover.crossing uv uw xy xz (i,k) (false,false) same).mp
    apply (flavoured_walls_cross (edgeWall uv) (edgeWall uw) (i,k)).mpr
    exact walls_at_square_cross uv uw vj wj (fun eq=>ne (Subtype.ext eq)) (fun eq=>diag (Subtype.ext eq))
  obtain ⟨m,ym,zm,diagM⟩ := convex_dual_crossing_corner cv xy xz cross
  have diff : y.val≠z.val := by
    intro eq
    -- A single wall cannot be transverse to itself.
    have sameW : edgeWall xy=edgeWall xz := edge_wall_of_equal_endpoints xy xz rfl eq
    rw [sameW] at cross
    obtain ⟨q,in_,out⟩ := cross.2.1
    exact out in_
  obtain ⟨one,two⟩ := parallel_square_edges_discard_same_halfspace xy ym xz zm diff
    (fun eq=>diagM (Subtype.ext eq))
  have p : chamberWallLabel N ym=chamberWallLabel N xz :=
    Subtype.ext (congrArg (point N) (Subtype.ext two.symm))
  have q : chamberWallLabel N zm=chamberWallLabel N xy :=
    Subtype.ext (congrArg (point N) (Subtype.ext one.symm))
  exact ⟨m,⟨ym,by unfold unorientedChamberLabel; rw [p];exact lab',
    by unfold chamberSign;rw [p];exact bit'⟩,
    ⟨zm,by unfold unorientedChamberLabel;rw [q];exact lab,
      by unfold chamberSign;rw [q];exact bit⟩⟩

def localOfConvexChamber : Local (chamberCommutes (S:=S) N) S where
  edge a := signedChamberEdge N a true
  injective_edges a := by
    constructor
    · rintro x y z ⟨e,label,s⟩ ⟨f,label',s'⟩
      by_contra diff
      exact chamber_directions_distinct N cover e f diff (label.trans label'.symm)
    · intro x y z e f
      obtain ⟨e,label,s⟩ := reverse_signed_chamber_edge N cover e
      obtain ⟨f,label',s'⟩ := reverse_signed_chamber_edge N cover f
      by_contra diff
      exact chamber_directions_distinct N cover e f diff (label.trans label'.symm)
  corners a b rel := by
    constructor
    · exact fun {_ _ _} e f => chamber_commuting_corner N cover cv rel e f
    · intro x y z e f
      obtain ⟨w,u,v⟩ := chamber_commuting_corner N cover cv rel (reverse_signed_chamber_edge N cover e) f
      exact ⟨w,u,reverse_signed_chamber_edge N cover v⟩
    · intro x y z e f
      obtain ⟨w,u,v⟩ := chamber_commuting_corner N cover cv rel e (reverse_signed_chamber_edge N cover f)
      exact ⟨w,reverse_signed_chamber_edge N cover u,v⟩
    · intro x y z e f
      obtain ⟨w,u,v⟩ := chamber_commuting_corner N cover cv rel
        (reverse_signed_chamber_edge N cover e) (reverse_signed_chamber_edge N cover f)
      exact ⟨w,reverse_signed_chamber_edge N cover u,reverse_signed_chamber_edge N cover v⟩

def chamberArtinWeight (x y : S) : Artin (chamberCommutes (S:=S) N) := by
  classical
  exact if e : chamberAdj x y then ArtinWords.letter _ (unorientedChamberLabel N e,chamberSign N e) else 1

theorem chamber_weight_of_edge {x y : S} (e : chamberAdj x y) :
    chamberArtinWeight N x y=ArtinWords.letter _ (unorientedChamberLabel N e,chamberSign N e) := by
  classical
  exact dite_eq_left e

include cover in
theorem chamber_weights_closed (o : S) : Closed (convexDualGrading cv o) (chamberArtinWeight N) where
  inverse := by
    intro x y e
    change chamberAdj x y at e
    rw [chamber_weight_of_edge N e.symm,chamber_weight_of_edge N e,
      unoriented_chamber_label_of_reverse N e,chamber_sign_of_reverse N cover e,signed_inv]
  square := by
    intro x y z w xy yw xz zw ne diag
    change chamberAdj x y at xy
    change chamberAdj y w at yw
    change chamberAdj x z at xz
    change chamberAdj z w at zw
    obtain ⟨p,q⟩ := parallel_square_edges_discard_same_halfspace xy yw xz zw
      (fun eq=>ne (Subtype.ext eq)) (fun eq=>diag (Subtype.ext eq))
    have left : chamberWallLabel N yw=chamberWallLabel N xz :=
      Subtype.ext (congrArg (point N) (Subtype.ext q.symm))
    have right : chamberWallLabel N zw=chamberWallLabel N xy :=
      Subtype.ext (congrArg (point N) (Subtype.ext p.symm))
    rw [chamber_weight_of_edge N xy,chamber_weight_of_edge N yw,
      chamber_weight_of_edge N xz,chamber_weight_of_edge N zw]
    have labsLeft : unorientedChamberLabel N yw=unorientedChamberLabel N xz := by
      unfold unorientedChamberLabel
      rw [left]
    have labsRight : unorientedChamberLabel N zw=unorientedChamberLabel N xy := by
      unfold unorientedChamberLabel
      rw [right]
    have signLeft : chamberSign N yw=chamberSign N xz := congrArg (quotientWallSign (flipChamberLabel N)) left
    have signRight : chamberSign N zw=chamberSign N xy := congrArg (quotientWallSign (flipChamberLabel N)) right
    rw [labsLeft,labsRight,signLeft,signRight]
    have relation := gen_commute (E:=chamberCommutes (S:=S) N)
      (show chamberCommutes N (unorientedChamberLabel N xy) (unorientedChamberLabel N xz) from
        ⟨x,y,z,w,xy,xz,yw,zw,ne,diag,rfl,rfl⟩)
    cases chamberSign N xy <;> cases chamberSign N xz
    · exact relation.inv_inv.eq
    · exact relation.inv_left.eq
    · exact relation.inv_right.eq
    · exact relation.eq

variable (disc : Discrete seeds)
variable (keeps : letI := vertexAction disc; ∀ (h : H) {x : Vertices seeds}, x ∈ S → h.val • x ∈ S)

omit [Finite (ChamberLabels (S:=S) N)] in
include disc keeps in
theorem chamber_signed_labels_move (k : N) {x y : S} (e : chamberAdj x y) :
    letI := dualSubsetAction disc H keeps
    chamberWallLabel N (x:=k • x) (y:=k • y) (translate_edge k.val.val e)=chamberWallLabel N e := by
  let _ := dualSubsetAction disc H keeps
  apply Subtype.ext
  change point N (edgeWall (translate_edge k.val.val e))=point N (edgeWall e)
  rw [edge_wall_through_translation disc k.val.val e]
  exact orbit_move k _

include disc keeps in
theorem chamber_local_equivariant :
    letI := dualSubsetAction disc H keeps
    ∀ a,Equivariant N ((localOfConvexChamber N cover cv).edge a) := by
  let _ := dualSubsetAction disc H keeps
  rintro a k x y ⟨e,h,s⟩
  refine ⟨translate_edge k.val.val e,?_,?_⟩
  · unfold unorientedChamberLabel at h ⊢
    rw [chamber_signed_labels_move N disc keeps k e]
    exact h
  · unfold chamberSign at s ⊢
    rw [chamber_signed_labels_move N disc keeps k e]
    exact s

include disc keeps in
theorem special_development_of_convex_chamber
    (compact : letI := dualSubsetAction disc H keeps; Finite (Orbit N S)) (o : S)
    (free : letI := dualSubsetAction disc H keeps; ∀ k : N,k • o=o → k=1) :
    letI := dualSubsetAction disc H keeps
    let Y := quotientLocal (localOfConvexChamber N cover cv) (chamber_local_equivariant N cover cv disc keeps)
    ∃ (f : N ≃* loops Y (point N o)) (e : S ≃ Development.sites Y (point N o)),
      (∀ g x,(e (g • x)).val=(f g).val*(e x).val) ∧
      (∀ x,Development.proj Y (point N o) (e x)=point N x) ∧
      ∀ a x y,signedChamberEdge N a true x y ↔ (e y).val=(e x).val*gen _ a := by
  let _ := dualSubsetAction disc H keeps
  let _ : Finite (Orbit N S) := compact
  apply development_of_equivariant_local_labels _ (convexDualGrading cv o) o
    (convex_dual_zero cv o) (convex_dual_root cv o) free
    (fun k {_ _} e=>translate_edge k.val.val e)
    (chamber_local_equivariant N cover cv disc keeps)
    (chamberArtinWeight N) (chamber_weights_closed N cover cv o)
  · intro k x y e
    change chamberAdj x y at e
    rw [chamber_weight_of_edge N (translate_edge k.val.val e),chamber_weight_of_edge N e]
    unfold chamberSign unorientedChamberLabel
    rw [chamber_signed_labels_move N disc keeps k e]
  · intro x y e
    change chamberAdj x y at e
    by_cases side : chamberSign N e=true
    · exact ⟨_,.inl ⟨e,rfl,side⟩⟩
    · have negative : chamberSign N e=false := Bool.eq_false_iff.mpr side
      exact ⟨_,.inr (reverse_signed_chamber_edge N cover ⟨e,rfl,negative⟩)⟩
  · rintro a x y ⟨e,label,bit⟩
    exact ⟨e,by rw [chamber_weight_of_edge N e,label,bit];rfl⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.special_development_of_convex_chamber
