import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotEdgeFaces

/-! The edge and square moves inside a peripheral model are actual
face incidences in the augmented cubical complex. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} {P : Peripheral X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRedSquares : DecidableEq (Hyperplane X) := Classical.decEq _

theorem single_corners (b : L) {x y : P.W} (e : P.Y.edge b x y) (s : Mask X) :
    (single P b e s).corner ∅ = (x,s) ∧
    (single P b e s).corner {wall X b (P.map_edge b e)} =
      (y,s+unit X (wall X b (P.map_edge b e))) := by
  constructor <;> simp [RedCube.corner,single,Cube.single,Cube.corner]

/-- A red edge is a red face when its two corners coincide with the
corresponding corners of the bigger cube. -/
theorem single_face (b : L) {x y : P.W} (e : P.Y.edge b x y) (s : Mask X) (B : RedCube P)
    (offset : Finset (Hyperplane X)) (sub : offset ⊆ B.base.axes)
    (kept : wall X b (P.map_edge b e) ∈ B.base.axes)
    (off : wall X b (P.map_edge b e) ∉ offset)
    (lo : B.corner offset = (x,s))
    (hi : B.corner (insert (wall X b (P.map_edge b e)) offset) =
      (y,s+unit X (wall X b (P.map_edge b e)))) :
    Face (single P b e s) B := by
  let h := wall X b (P.map_edge b e)
  refine ⟨offset,sub,Finset.disjoint_singleton_right.mpr off,Finset.singleton_subset_iff.mpr kept,?_⟩
  intro r allowed
  change r ⊆ {h} at allowed
  rcases r.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simpa only [Finset.union_empty] using (single_corners b e s).1.trans lo.symm
  · obtain rfl := Finset.mem_singleton.mp (allowed ha)
    have eq : r = {h} := Finset.Subset.antisymm allowed (Finset.singleton_subset_iff.mpr ha)
    rw [eq,show offset ∪ {h} = insert h offset by ext; simp]
    exact (single_corners b e s).2.trans hi.symm

/-- The commuting directions of a peripheral square give one red
2-cell over the corresponding square of the ambient model. -/
def square {a b : L} (comm : E a b) (rev : E b a) (apart : a ≠ b)
    {x y z w : P.W} (xy : P.Y.edge a x y) (xz : P.Y.edge b x z)
    (yw : P.Y.edge b y w) (zw : P.Y.edge a z w) (s : Mask X) : RedCube P := by
  let A := P.map_edge a xy
  let B := P.map_edge b xz
  let H := wall X _ A
  let K := wall X _ B
  have ne : H ≠ K := fun e => apart (congrArg (color X) e)
  have keyA : wall X a (P.map_edge a zw) = H :=
    (parallel X true true a b (.inl comm) A B (P.map_edge b yw) (P.map_edge a zw)).symm
  have keyB : wall X b (P.map_edge b yw) = K :=
    (parallel X true true b a (.inr comm) B A (P.map_edge a zw) (P.map_edge b yw)).symm
  let C := Cube.box H K ne (show adj X H K from comm) (show adj X K H from rev)
    (refines X a A) (refines X b B) ⟨P.map_edge b yw,keyB⟩ ⟨P.map_edge a zw,keyA⟩ s
  refine ⟨C,fun t => if H ∈ t then (if K ∈ t then w else y) else (if K ∈ t then z else x),
    ?_,?_,?_⟩
  · intro t
    change (if H ∈ t ∩ {H,K} then (if K ∈ t ∩ {H,K} then w else y)
      else (if K ∈ t ∩ {H,K} then z else x)) =
        (if H ∈ t then (if K ∈ t then w else y) else (if K ∈ t then z else x))
    simp
  · intro t
    change P.vertex (if H ∈ t then (if K ∈ t then w else y) else (if K ∈ t then z else x)) =
      (if H ∈ t then (if K ∈ t then P.vertex w else P.vertex y) else (if K ∈ t then P.vertex z else P.vertex x))
    split_ifs <;> rfl
  · intro t _ k hk off
    change k ∈ {H,K} at hk
    rcases Finset.mem_insert.mp hk with rfl | part
    · rw [show color X H = a from rfl]
      by_cases has : K ∈ t
      · simpa [off,has,ne.symm] using zw
      · simpa [off,has,ne.symm] using xy
    · obtain rfl := Finset.mem_singleton.mp part
      rw [show color X K = b from rfl]
      by_cases has : H ∈ t
      · simpa [off,has,ne] using yw
      · simpa [off,has,ne] using xz

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube.single_face
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube.square
