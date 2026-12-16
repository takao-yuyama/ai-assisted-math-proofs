import WellNestedWordProblem.CubicalGeometry.AmbientWallAlphabet

/-! The ordered representatives choose an arbitrary orientation
for a finite wall label. The orientation change under the
ambient action is independent of which side represents the wall. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
attribute [local instance] Electric.Combing.toGroup
open scoped Classical
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNCubeAmbientSignedWallLabels : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

variable (N : Subgroup A) [N.Normal] [N.FiniteIndex]
local instance instMulActionOrbitSubtypeMemSubgroupOrientedWalls_wNCubeAmbientSignedWallLabels : MulAction A (Orbit N (OrientedWalls seeds)) := normalOrbitAction N
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNCubeAmbientSignedWallLabels : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N

local notation "Q" => (Orbit N (OrientedWalls seeds))
local notation "Op" => (oppositeWallOrbit N (seeds:=seeds))
local notation "Read" => (point N (V:=OrientedWalls seeds))

def ambientWallLabelPositive (g : A) (l : WallOrbitAlphabet (seeds:=seeds) N) : Bool :=
  if h : ∃ q : Q,l=some s(q,Op q) then
    decide (quotientWallSign Op (g • h.choose)=quotientWallSign Op h.choose)
  else true

theorem ambient_wall_label_positive_reads_pair
    (different : ∀ q : Q,Op q≠q) (g : A) (q : Q) :
    ambientWallLabelPositive N g (some s(q,Op q))=
      decide (quotientWallSign Op (g • q)=quotientWallSign Op q) := by
  unfold ambientWallLabelPositive
  split
  · rename_i exists_
    let v := exists_.choose
    have match_ : s(q,Op q)=s(v,Op v) := Option.some.inj exists_.choose_spec
    rcases Sym2.eq_iff.mp match_ with ⟨r,_⟩|⟨_,r⟩
    · change decide (quotientWallSign Op (g • v)=quotientWallSign Op v)=_
      rw [←r]
    · change decide (quotientWallSign Op (g • v)=quotientWallSign Op v)=_
      rw [←r,←ambient_opposite_wall_orbit_natural,
        quotientWallSign_opposite Op (opposite_wall_orbit_involutive N) different,
        quotientWallSign_opposite Op (opposite_wall_orbit_involutive N) different]
      cases quotientWallSign Op (g • q) <;> cases quotientWallSign Op q <;> rfl
  · rename_i absent
    have present : ∃ v : Q, (some s(q,Op q) : WallOrbitAlphabet N)=some s(v,Op v) := ⟨q,rfl⟩
    exact (absent present).elim

variable (disc : Discrete seeds)

def ambientWallArtinEquiv (g : A) : Artin (finiteCrossingLabels Read Op)≃*Artin (finiteCrossingLabels Read Op) :=
  signedArtinEquiv (ambientWallAlphabetPerm N g) (ambientWallLabelPositive N g)
    (ambient_wall_alphabet_preserves_crossing N disc g)

theorem ambient_wall_artin_equiv_maps_letter (g : A) (d : WallOrbitAlphabet (seeds:=seeds) N×Bool) :
    ambientWallArtinEquiv N disc g (letter (finiteCrossingLabels Read Op) d)=
      letter (finiteCrossingLabels Read Op)
        (signedLetterMap (ambientWallAlphabetPerm N g) (ambientWallLabelPositive N g) d) :=
  signed_artin_map_letter _ _ (fun a b=>(ambient_wall_alphabet_preserves_crossing N disc g a b).mp) d

theorem ambient_wall_action_on_salvetti_weights
    (P : SalvettiWallLabels seeds (finiteCrossingLabels Read Op))
    (labels : P.label=finiteWallLabel Read Op) (signs : P.sign=finiteWallSign Read Op)
    (different : ∀ q : Q,Op q≠q)
    (g : A) {x y : Vertices seeds} (edge : (dualGraph seeds).Adj x.val y.val) :
    let _ := vertexAction disc
    salvettiEdgeWeight P (g • x) (g • y)=ambientWallArtinEquiv N disc g (salvettiEdgeWeight P x y) := by
  let _ := vertexAction disc
  dsimp only
  let e' : (dualGraph seeds).Adj (g • x).val (g • y).val := translate_edge g edge
  rw [salvetti_edge_weight_of_adj P e',salvetti_edge_weight_of_adj P edge,
    ambient_wall_artin_equiv_maps_letter,labels,signs]
  rw [finite_label_of_edge Read Op edge,finite_label_of_edge Read Op e']
  have moves : Read (edgeWall e')=g • Read (edgeWall edge) := by
    change Read (edgeWall (translate_edge g edge))=_
    rw [edge_wall_through_translation disc g edge]
    rfl
  have finiteSign {a b : Vertices seeds} (e : (dualGraph seeds).Adj a.val b.val) :
      finiteWallSign Read Op (discardedHalfspace e)=quotientWallSign Op (Read (edgeWall e)) := by
    have mem : discardedHalfspace e∈orbits seeds := (edgeWall e).property
    simp only [finiteWallSign,dite_eq_left mem,edgeWall]
  rw [finiteSign e',finiteSign edge]
  change letter (finiteCrossingLabels Read Op) _=letter (finiteCrossingLabels Read Op) _
  apply congrArg (letter (finiteCrossingLabels Read Op))
  apply Prod.ext
  · exact (ambient_edge_wall_label N disc g edge).symm
  · change quotientWallSign Op (Read (edgeWall e'))=_
    rw [moves]
    let q := Read (edgeWall edge)
    change quotientWallSign Op (g • q)=
      (if quotientWallSign Op q then ambientWallLabelPositive N g (some s(q,Op q))
        else !(ambientWallLabelPositive N g (some s(q,Op q))))
    rw [ambient_wall_label_positive_reads_pair N different]
    cases quotientWallSign Op q <;> cases quotientWallSign Op (g • q) <;> simp

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.ambient_wall_action_on_salvetti_weights
