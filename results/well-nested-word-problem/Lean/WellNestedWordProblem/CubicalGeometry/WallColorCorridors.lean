import WellNestedWordProblem.CubicalGeometry.DescendingColors

/-! Colour consistency along the sequence of intermediate facets
traversed by an annulus. A lower colour on an adjacent wall is
preserved along the entire sequence. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring
variable {V:Type} (N:V→Finset V) {p:Nat}

theorem same_lower_neighbor (k:Nat) (a b:V→Fin p) (v w:V) (near:w∈N v)
    (low:a w<a v ∨ b w<b v) (agree:Same N (k+1) a b v):a w=b w:=
  (agree.2 w near low).color N

/-- In a chain of chambers glued across higher-colour walls, if
the two end walls are adjacent and the final end wall is adjacent
to every intermediate wall, the two boundary colours cannot agree. -/
theorem corridor (k n:Nat) (paint:Nat→V→Fin p) (wall:Nat→V) (left right:V) (j:Fin p)
    (proper:∀x y,y∈N x → paint 0 x≠paint 0 y)
    (touch:right∈N left) (side:∀i,i<n → right∈N (wall i))
    (high:∀i,i<n → j<paint i (wall i))
    (match_:∀i,i<n → Same N (k+1) (paint i) (paint (i+1)) (wall i))
    (first:paint 0 left=j) (last:paint n right=j):False:=by
  have carry:∀l,l≤n → paint l right=j → paint 0 right=j:=by
    intro l
    induction l with
    | zero=>exact fun _ h=>h
    | succ l ih=>
      intro bounds eq
      have small:l<n:=by omega
      have agree:=match_ l small
      have higher:paint (l+1) right<paint (l+1) (wall l):=by
        rw [eq,←agree.color N]
        exact high l small
      exact ih (by omega) ((same_lower_neighbor N k _ _ _ _ (side l small) (Or.inr higher) agree).trans eq)
  exact proper left right touch (first.trans (carry n le_rfl last).symm)

#print axioms corridor
end WellNestedWordProblem.CubicalGeometry.WallColoring
