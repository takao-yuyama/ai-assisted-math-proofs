import WellNestedWordProblem.CubicalGeometry.SpecialCoverFromWallContacts
import WellNestedWordProblem.CubicalGeometry.FiniteCornerOrbits

/-! Keeping the diagonal wall-pair orbits separate from the
distinct incident pairs rules out wall inversions and
identification of distinct directions in one vertex link. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.CubicalGeometry.WallColoring
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNCubeDistinctWallContacts : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

def cornerWalls (c : DualCorner seeds) : OrientedWalls seeds×OrientedWalls seeds :=
  (edgeWall c.toLeft,edgeWall c.toRight)

theorem corner_wall_reads_translate (disc : Discrete seeds) (g : A) (c : DualCorner seeds) :
    cornerWalls (moveCorner disc g c)=(g • (cornerWalls c).1,g • (cornerWalls c).2) := by
  apply Prod.ext
  · exact edge_wall_through_translation disc g c.toLeft
  · exact edge_wall_through_translation disc g c.toRight

theorem distinct_corner_wall_reads (c : DualCorner seeds) (distinct : c.left≠c.right) (flip : Bool) :
    (cornerWalls c).1≠flavouredWall (cornerWalls c).2 flip := by
  intro eq
  have ve := congrArg Subtype.val eq
  cases flip
  · change discardedHalfspace c.toLeft=discardedHalfspace c.toRight at ve
    apply distinct
    apply Subtype.ext
    apply Orientation.ext_chosen
    ext U
    rw [chosen_after_discard c.toLeft U,chosen_after_discard c.toRight U,ve]
  · change discardedHalfspace c.toLeft=(discardedHalfspace c.toRight)ᶜ at ve
    have left := (discarded_mem_of_edge c.toLeft).1
    have right := (discarded_mem_of_edge c.toRight).1
    have other := (c.center.val.opposite _ (c.center.val.contained right)).mp (ve ▸ left)
    exact other right

private theorem finite_diagonal_wall_pool :
    ∃ (I : Type) (_ : Finite I) (rep : I→OrientedWalls seeds),
      ∀ w : OrientedWalls seeds,∃ (i : I) (g : A),g • rep i=w := by
  let I := Orbit A (OrientedWalls seeds)
  let _ : Finite I := finitely_many_ambient_oriented_wall_orbits
  let rep (i : I) := i.out
  refine ⟨I,inferInstance,rep,?_⟩
  intro w
  let i := point A w
  have eq : point A (rep i)=point A w := Quotient.out_eq i
  exact ⟨i,Quotient.exact eq.symm⟩

theorem finite_cover_preserves_wall_directions
    (disc : Discrete seeds) {I : Type} [Finite I] (ports : I→DualCorner seeds)
    (cover : ∀ c : DualCorner seeds,∃ g i,ports i=moveCorner disc g c)
    (given : FiniteIndexNormalSubgroup A)
    (sep : ∀ u v : OrientedWalls seeds, WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparable
      ((MulAction.stabilizer A u : Set A)*(MulAction.stabilizer A v : Set A))) :
    ∃ N : FiniteIndexNormalSubgroup A,N.toSubgroup≤given.toSubgroup ∧
      (∀ w : OrientedWalls seeds,∀ k : N.toSubgroup,k • w≠oppositeWall w) ∧
      ∀ c : DualCorner seeds,c.left≠c.right → ∀ (flip : Bool) (k : N.toSubgroup),
        k • (cornerWalls c).1≠flavouredWall (cornerWalls c).2 flip := by
  classical
  obtain ⟨J,number,rep,native⟩ := finite_diagonal_wall_pool (seeds:=seeds)
  let _ : Finite J := number
  let Q := {i : I // (ports i).left≠(ports i).right}×Bool
  let yes (j : J) : OrientedWalls seeds×OrientedWalls seeds := (rep j,rep j)
  let no : J⊕Q→OrientedWalls seeds×OrientedWalls seeds :=
    Sum.elim (fun j => (rep j,oppositeWall (rep j)))
      (fun i => ((cornerWalls (ports i.1.val)).1,flavouredWall (cornerWalls (ports i.1.val)).2 i.2))
  have disjoint (j : J) (i : J⊕Q) : ¬∃ g : A,g • (yes j).1=(no i).1 ∧ g • (yes j).2=(no i).2 := by
    rintro ⟨g,first,last⟩
    have eq : (no i).1=(no i).2 := first.symm.trans last
    cases i with
    | inl k => exact opposite_wall_ne (rep k) eq.symm
    | inr k => exact distinct_corner_wall_reads (ports k.1.val) k.1.property k.2 eq
  obtain ⟨N,small,test⟩ := finite_cover_separates_pair_orbit_banks yes no given disjoint (fun j => sep (rep j) (rep j))
  have exclude {u v : OrientedWalls seeds} {i : J⊕Q} (h : A)
      (atU : h • (no i).1=u) (atV : h • (no i).2=v) (k : N.toSubgroup) :
      k • u≠v := by
    intro equal
    obtain ⟨j,g,hits⟩ := native u
    apply test j i g h
    have samePair : (g • (yes j).1,g • (yes j).2)=(u,u) := Prod.ext hits hits
    rw [samePair,atU,atV]
    refine ⟨1,⟨1,N.toSubgroup.one_mem,by rw [one_mul,one_smul]⟩,⟨k.val,k.property,?_⟩⟩
    change k.val • u=v at equal
    simpa only [mul_one] using equal
  refine ⟨N,small,?_ ,?_⟩
  · intro w k
    obtain ⟨j,g,h⟩ := native w
    have read : g • oppositeWall (rep j)=oppositeWall w := by
      rw [←opposite_wall_move g (rep j),h]
    exact exclude g (i:=.inl j) h read k
  · intro c distinct flip k
    let _ := vertexAction disc
    obtain ⟨g,i,arrives⟩ := cover c
    have notSame : (ports i).left≠(ports i).right := by
      rw [arrives]
      exact fun same => distinct ((MulAction.injective g)
        (show g • c.left=g • c.right from same))
    have h := corner_wall_reads_translate disc g c
    rw [←arrives] at h
    have hw₁ : (cornerWalls (ports i)).1=g • (cornerWalls c).1 := congrArg Prod.fst h
    have hw₂ : (cornerWalls (ports i)).2=g • (cornerWalls c).2 := congrArg Prod.snd h
    apply exclude g⁻¹ (i:=.inr (⟨i,notSame⟩,flip)) _ _ k
    · change g⁻¹ • (cornerWalls (ports i)).1=(cornerWalls c).1
      rw [hw₁,inv_smul_smul]
    · change g⁻¹ • flavouredWall (cornerWalls (ports i)).2 flip=flavouredWall (cornerWalls c).2 flip
      rw [hw₂,flavoured_wall_natural,inv_smul_smul]

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.finite_cover_preserves_wall_directions
