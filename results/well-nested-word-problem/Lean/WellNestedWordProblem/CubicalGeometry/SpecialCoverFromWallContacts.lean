import WellNestedWordProblem.CubicalGeometry.WallContactGeometry
import WellNestedWordProblem.CubicalGeometry.WallPairSeparability

/-! A finite normal cover is special once it is free at the base
vertex, preserves the two sides of each wall, and separates the
incident wall pairs that must retain their distinct contact types. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.CubicalGeometry.WallColoring
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNCubeSpecialCoverFromWallContacts : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

variable (N : Subgroup A)

private theorem point_of_wall_eq_iff {u v : OrientedWalls seeds} :
    point N u=point N v ↔ ∃ k : N,k • u=v := by
  exact ⟨fun e => Quotient.exact e.symm,fun e => (Quotient.sound e).symm⟩

def oppositeWallOrbit : Orbit N (OrientedWalls seeds) → Orbit N (OrientedWalls seeds) :=
  Quotient.map oppositeWall (fun x y ⟨k,eq⟩ => ⟨k,by
    change k.val • oppositeWall y=oppositeWall x
    rw [←opposite_wall_move k.val y]
    exact congrArg oppositeWall eq⟩)

theorem opposite_wall_orbit_involutive : Function.Involutive (oppositeWallOrbit N (seeds:=seeds)) := by
  intro v
  obtain ⟨w,rfl⟩ := Quotient.mk_surjective v
  exact congrArg (point N) (opposite_wall_twice w)

theorem finitely_many_ambient_oriented_wall_orbits : Finite (Orbit A (OrientedWalls seeds)) := by
  classical
  let WallSeed := {U : Set A // U∈seeds}
  let into (u : WallSeed) : seeds.toFinset := ⟨u.val,List.mem_toFinset.mpr u.property⟩
  let _ : Finite WallSeed := Finite.of_injective into (by
    intro x y e
    have eq : x.val=y.val := congrArg (fun u : seeds.toFinset => u.val) e
    exact Subtype.ext eq)
  let asWall (U : WallSeed) : OrientedWalls seeds := ⟨U.val,⟨U.val,U.property,1,.inl (shift_one _).symm⟩⟩
  let image (a : WallSeed×Bool) : Orbit A (OrientedWalls seeds) :=
    point A (if a.2 then asWall a.1 else oppositeWall (asWall a.1))
  have all : Function.Surjective image := by
    intro q
    obtain ⟨w,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨U,hU,g,left|right⟩ := w.property
    · let seed : WallSeed := ⟨U,hU⟩
      have move : g • asWall seed=w := Subtype.ext left.symm
      refine ⟨(seed,true),?_⟩
      change point A (asWall seed)=point A w
      exact (orbit_move g _).symm.trans (congrArg (point A) move)
    · let seed : WallSeed := ⟨U,hU⟩
      have move : g • oppositeWall (asWall seed)=w := Subtype.ext ((shifted_compl g U).trans right.symm)
      refine ⟨(seed,false),?_⟩
      change point A (oppositeWall (asWall seed))=point A w
      exact (orbit_move g _).symm.trans (congrArg (point A) move)
  exact Finite.of_surjective image all

variable [N.FiniteIndex]

theorem finitely_many_oriented_wall_orbits : Finite (Orbit N (OrientedWalls seeds)) := by
  let _ : Finite (Orbit A (OrientedWalls seeds)) := finitely_many_ambient_oriented_wall_orbits
  infer_instance

variable (disc : Discrete seeds)

def flavouredWall (u : OrientedWalls seeds) (flip : Bool) : OrientedWalls seeds :=
  if flip then oppositeWall u else u

theorem flavoured_wall_natural (g : A) (u : OrientedWalls seeds) (flip : Bool) :
    flavouredWall (g • u) flip=g • flavouredWall u flip := by
  cases flip
  · rfl
  · exact opposite_wall_move g u

theorem flavoured_walls_cross (u v : OrientedWalls seeds) (bits : Bool×Bool) :
    WallCrosses (flavouredWall u bits.1) (flavouredWall v bits.2) ↔ WallCrosses u v := by
  rcases bits with ⟨l,r⟩
  cases l <;> cases r <;> simp [flavouredWall,wall_crosses_flip_left,wall_crosses_flip_right]

include disc in
theorem salvetti_labels_of_wall_contact_cover
    (noswap : ∀ (w : OrientedWalls seeds) (k : N), k • w≠oppositeWall w)
    (distinct : ∀ {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
      (xz : (dualGraph seeds).Adj x.val z.val), y≠z →
      ∀ k : N,k • edgeWall xy≠edgeWall xz ∧ k • edgeWall xy≠oppositeWall (edgeWall xz))
    (noMix : ∀ {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
      (xz : (dualGraph seeds).Adj x.val z.val), y≠z →
      ∀ {a b c : Vertices seeds} (ab : (dualGraph seeds).Adj a.val b.val)
        (ac : (dualGraph seeds).Adj a.val c.val) (bits : Bool×Bool), WallCrosses (edgeWall ab) (edgeWall ac) →
        SamePairOver N (flavouredWall (edgeWall ab) bits.1,flavouredWall (edgeWall ac) bits.2)
          (edgeWall xy,edgeWall xz) → WallCrosses (edgeWall xy) (edgeWall xz)) :
    letI := vertexAction disc
    let read := point N (V:=OrientedWalls seeds)
    let op := oppositeWallOrbit N (seeds:=seeds)
    let E := finiteCrossingLabels read op
    ∃ P : SalvettiWallLabels seeds E,
      P.label=finiteWallLabel read op ∧
      P.sign=@finiteWallSign A (Orbit N (OrientedWalls seeds)) _ (finitely_many_oriented_wall_orbits N) seeds read op ∧
      (∀ a,¬ E a a) ∧
      ∀ (k : N) {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val),
        P.label (discardedHalfspace (translate_edge k.val e))=P.label (discardedHalfspace e) ∧
        P.sign (discardedHalfspace (translate_edge k.val e))=P.sign (discardedHalfspace e) := by
  let _ := vertexAction disc
  let Q := Orbit N (OrientedWalls seeds)
  let _ : Finite Q := finitely_many_oriented_wall_orbits N
  let read := point N (V:=OrientedWalls seeds)
  let op := oppositeWallOrbit N (seeds:=seeds)
  have twist : ∀ u,read (oppositeWall u)=op (read u) := fun _ => rfl
  have nofixed (q : Q) : op q≠q := by
    obtain ⟨u,rfl⟩ := Quotient.mk_surjective q
    intro flip
    obtain ⟨k,bad⟩ := (point_of_wall_eq_iff N (u:=u) (v:=oppositeWall u)).mp flip.symm
    exact noswap u k bad
  have separate {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
      (xz : (dualGraph seeds).Adj x.val z.val) (different : y≠z) :
      edgeWallPair read op xy≠edgeWallPair read op xz := by
    intro both
    rcases Sym2.eq_iff.mp both with ⟨left,_⟩|⟨right,_⟩
    · obtain ⟨k,bad⟩ := (point_of_wall_eq_iff N).mp left
      exact (distinct xy xz different k).1 bad
    · obtain ⟨k,bad⟩ := (point_of_wall_eq_iff N (v:=oppositeWall (edgeWall xz))).mp right
      exact (distinct xy xz different k).2 bad
  have orientPair {u v : OrientedWalls seeds} (eq : s(read u,op (read u))=s(read v,op (read v))) :
      ∃ flip : Bool,read (flavouredWall u flip)=read v := by
    rcases Sym2.eq_iff.mp eq with ⟨h,_⟩|⟨_,h⟩
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have fill {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val) (xz : (dualGraph seeds).Adj x.val z.val)
      (cross : finiteCrossingLabels read op (some (edgeWallPair read op xy)) (some (edgeWallPair read op xz))) :
      ∃ w : Vertices seeds,(dualGraph seeds).Adj y.val w.val ∧ (dualGraph seeds).Adj z.val w.val ∧ x≠w := by
    obtain ⟨a,b,c,d,ab,ac,bd,cd,ne,ad,first,second⟩ := cross
    have diff : y≠z := by
      intro same
      subst z
      exact separate ab ac ne (Option.some.inj (first.symm.trans second))
    obtain ⟨s,readU⟩ := orientPair ((Option.some.inj first).symm)
    obtain ⟨t,readV⟩ := orientPair ((Option.some.inj second).symm)
    have crosses := walls_at_square_cross ab ac bd cd ne ad
    obtain ⟨k,kEq⟩ := (point_of_wall_eq_iff N).mp readU
    obtain ⟨l,lEq⟩ := (point_of_wall_eq_iff N).mp readV
    change k.val • flavouredWall (edgeWall ab) s=edgeWall xy at kEq
    change l.val • flavouredWall (edgeWall ac) t=edgeWall xz at lEq
    have samePair : SamePairOver N (flavouredWall (edgeWall ab) s,flavouredWall (edgeWall ac) t)
        (edgeWall xy,edgeWall xz) :=
      ⟨1,⟨k.val,k.property,by simpa only [mul_one] using kEq⟩,⟨l.val,l.property,by simpa only [mul_one] using lEq⟩⟩
    exact walls_at_corner_fill_if_crossing xy xz (noMix xy xz diff ab ac (s,t) crosses samePair)
  let P := salvettiLabelsOfFiniteProjection read op separate (opposite_wall_orbit_involutive N) nofixed twist fill
  have move (k : N) {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
      (dualGraph seeds).Adj (k • x).val (k • y).val := translate_edge k.val e
  have keeps (k : N) {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
      P.label (discardedHalfspace (move k e))=P.label (discardedHalfspace e) ∧
        P.sign (discardedHalfspace (move k e))=P.sign (discardedHalfspace e) := by
    have same : read (edgeWall (move k e))=read (edgeWall e) := by
      rw [edge_wall_through_translation disc k.val e]
      exact orbit_move k _
    constructor
    · change finiteWallLabel read op _=finiteWallLabel read op _
      rw [finite_label_of_edge read op (move k e),finite_label_of_edge read op e]
      simp only [edgeWallPair,same]
    · classical
      change finiteWallSign read op _=finiteWallSign read op _
      have h₁ : discardedHalfspace (move k e)∈orbits seeds := (edgeWall (move k e)).property
      have h₂ : discardedHalfspace e∈orbits seeds := (edgeWall e).property
      simp only [finiteWallSign,dite_eq_left h₁,dite_eq_left h₂]
      exact congrArg (quotientWallSign op) same
  exact ⟨P,rfl,rfl,finite_crossing_labels_irrefl read op separate,keeps⟩

theorem finite_special_model_of_wall_contact_cover
    (vertices : letI := vertexAction disc
      Finite (Orbit A (Vertices seeds)))
    (free : letI := vertexAction disc
      ∀ (k : N),let base : Vertices seeds := ⟨principal seeds 1,.refl _⟩
      k • base=base → k=1)
    (noswap : ∀ (w : OrientedWalls seeds) (k : N), k • w≠oppositeWall w)
    (distinct : ∀ {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
      (xz : (dualGraph seeds).Adj x.val z.val), y≠z →
      ∀ k : N,k • edgeWall xy≠edgeWall xz ∧ k • edgeWall xy≠oppositeWall (edgeWall xz))
    (noMix : ∀ {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val)
      (xz : (dualGraph seeds).Adj x.val z.val), y≠z →
      ∀ {a b c : Vertices seeds} (ab : (dualGraph seeds).Adj a.val b.val)
        (ac : (dualGraph seeds).Adj a.val c.val) (bits : Bool×Bool), WallCrosses (edgeWall ab) (edgeWall ac) →
        SamePairOver N (flavouredWall (edgeWall ab) bits.1,flavouredWall (edgeWall ac) bits.2)
          (edgeWall xy,edgeWall xz) → WallCrosses (edgeWall xy) (edgeWall xz)) :
    FiniteSpecialModel N := by
  let _ := vertexAction disc
  let _ : Finite (Orbit A (Vertices seeds)) := vertices
  let _ : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N
  obtain ⟨P,_,_,irr,keeps⟩ := salvetti_labels_of_wall_contact_cover N disc noswap @distinct @noMix
  exact finite_special_model_of_dual_wall_labels P (finite_crossing_labels_symmetric _ _)
    irr (fun k {_ _} e=>translate_edge k.val e) keeps free

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.finite_special_model_of_wall_contact_cover
