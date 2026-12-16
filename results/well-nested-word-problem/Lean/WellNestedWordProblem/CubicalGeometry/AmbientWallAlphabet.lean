import WellNestedWordProblem.CubicalGeometry.SpecialCoverFromWallContacts
import WellNestedWordProblem.MalnormalSpecialQuotients.NormalOrbitAction
import WellNestedWordProblem.MalnormalSpecialQuotients.WeightAffineDevelopment

/-! When the special cover is normal, the ambient deck action
permutes its finite wall labels and preserves their crossing
graph. This is the underlying permutation of the signed action
on the Artin coordinates. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNCubeAmbientWallAlphabet : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

variable (N : Subgroup A) [N.Normal]

abbrev WallOrbitAlphabet := Option (Sym2 (Orbit N (OrientedWalls seeds)))

local instance instMulActionOrbitSubtypeMemSubgroupOrientedWalls_wNCubeAmbientWallAlphabet : MulAction A (Orbit N (OrientedWalls seeds)) := normalOrbitAction N

theorem ambient_opposite_wall_orbit_natural (g : A) (q : Orbit N (OrientedWalls seeds)) :
    oppositeWallOrbit N (g • q)=g • oppositeWallOrbit N q := by
  obtain ⟨w,rfl⟩ := Quotient.mk_surjective q
  exact congrArg (point N) (opposite_wall_move g w)

def ambientWallAlphabetPerm (g : A) : WallOrbitAlphabet (seeds:=seeds) N≃WallOrbitAlphabet (seeds:=seeds) N where
  toFun := Option.map (Sym2.map (g • ·))
  invFun := Option.map (Sym2.map (g⁻¹ • ·))
  left_inv := by
    intro l
    cases l with
    | none => rfl
    | some q =>
      change some (Sym2.map (g⁻¹ • ·) (Sym2.map (g • ·) q))=some q
      have inverse : (fun t : Orbit N (OrientedWalls seeds)=>g⁻¹ • t) ∘ (g • ·)=id := funext (fun _=>inv_smul_smul ..)
      rw [Sym2.map_map,inverse,Sym2.map_id]
      rfl
  right_inv := by
    intro l
    cases l with
    | none => rfl
    | some q =>
      change some (Sym2.map (g • ·) (Sym2.map (g⁻¹ • ·) q))=some q
      have inverse : (fun t : Orbit N (OrientedWalls seeds)=>g • t) ∘ (g⁻¹ • ·)=id := funext (fun _=>smul_inv_smul ..)
      rw [Sym2.map_map,inverse,Sym2.map_id]
      rfl

theorem ambient_wall_alphabet_perm_inverse (g : A) :
    (ambientWallAlphabetPerm (seeds:=seeds) N g).symm=ambientWallAlphabetPerm (seeds:=seeds) N g⁻¹ :=
  Equiv.ext (fun _=>rfl)

variable (disc : Discrete seeds)

theorem ambient_edge_wall_label (g : A) {x y : Vertices seeds} (e : (dualGraph seeds).Adj x.val y.val) :
    let _ := vertexAction disc
    ambientWallAlphabetPerm N g (some (edgeWallPair (point N) (oppositeWallOrbit N) e))=
      some (edgeWallPair (point N) (oppositeWallOrbit N) (x:=g • x) (y:=g • y) (translate_edge g e)) := by
  let _ := vertexAction disc
  let read := point N (V:=OrientedWalls seeds)
  let op := oppositeWallOrbit N (seeds:=seeds)
  let e' : (dualGraph seeds).Adj (g • x).val (g • y).val := translate_edge g e
  have moved : read (edgeWall e')=g • read (edgeWall e) := by
    rw [edge_wall_through_translation disc g e]
    rfl
  change some s(g • read (edgeWall e),g • op (read (edgeWall e)))=
    some s(read (edgeWall e'),op (read (edgeWall e')))
  rw [moved,show op (g • read (edgeWall e))=g • op (read (edgeWall e)) from
    ambient_opposite_wall_orbit_natural N g (read (edgeWall e))]

include disc in
theorem ambient_wall_alphabet_preserves_crossing (g : A) (u v : WallOrbitAlphabet (seeds:=seeds) N) :
    finiteCrossingLabels (point N) (oppositeWallOrbit N) u v ↔
      finiteCrossingLabels (point N) (oppositeWallOrbit N) (ambientWallAlphabetPerm N g u) (ambientWallAlphabetPerm N g v) := by
  let _ := vertexAction disc
  have forward (g : A) (u v : WallOrbitAlphabet (seeds:=seeds) N)
      (crosses : finiteCrossingLabels (point N) (oppositeWallOrbit N) u v) :
      finiteCrossingLabels (point N) (oppositeWallOrbit N) (ambientWallAlphabetPerm N g u)
        (ambientWallAlphabetPerm N g v) := by
    obtain ⟨x,y,z,w,xy,xz,yw,zw,diff,diag,first,last⟩ := crosses
    refine ⟨g • x,g • y,g • z,g • w,translate_edge g xy,translate_edge g xz,translate_edge g yw,
      translate_edge g zw,?_ ,?_,?_ ,?_⟩
    · exact fun same=>diff ((MulAction.toPerm g).injective same)
    · exact fun same=>diag ((MulAction.toPerm g).injective same)
    · rw [first,ambient_edge_wall_label N disc]
    · rw [last,ambient_edge_wall_label N disc]
  refine ⟨forward g u v,fun h=>?_⟩
  have back := forward g⁻¹ _ _ h
  rw [←ambient_wall_alphabet_perm_inverse] at back
  simpa only [Equiv.symm_apply_apply] using back

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.ambient_wall_alphabet_preserves_crossing
