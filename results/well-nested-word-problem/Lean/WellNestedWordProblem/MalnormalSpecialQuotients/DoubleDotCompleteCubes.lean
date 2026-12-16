import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCubes
import Mathlib.Data.Finset.NoncommProd

/-! The actual local model completes any clique of incident positive
directions to a cube. Adjacent labels act by completed rotations;
independence of the two partial edge maps keeps every untraversed
edge present. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite V]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotCompleteCubes : DecidableEq (Hyperplane X) := Classical.decEq _

variable (W : Finset (Hyperplane X))
variable (comm : ∀ h ∈ W, ∀ k ∈ W,h ≠ k → adj X h k)

private def offsetWord (s : Finset (Hyperplane X)) (hs : s ⊆ W) : Artin (adj X) :=
  s.noncommProd (gen (adj X)) (fun a ha b hb distinct => gen_commute (comm a (hs ha) b (hs hb) distinct))

variable (x : V)

private def atCorner (s : Finset (Hyperplane X)) (hs : s ⊆ W) : V :=
  (actionHom (refined X) (offsetWord W comm s hs))⁻¹ x

private theorem corner_empty :
    atCorner W comm x ∅ (Finset.empty_subset _) = x := by
  change (actionHom (refined X) 1)⁻¹ x = x
  simp only [map_one,inv_one,Equiv.Perm.one_apply]

private theorem corner_equal {s r : Finset (Hyperplane X)} (hs : s ⊆ W) (hr : r ⊆ W)
    (eq : s = r) : atCorner W comm x s hs = atCorner W comm x r hr := by
  subst r
  rfl

private theorem corner_insert (s : Finset (Hyperplane X)) (hs : s ⊆ W)
    (a : Hyperplane X) (ha : a ∈ W) (off : a ∉ s) :
    atCorner W comm x (insert a s) (Finset.insert_subset ha hs) =
      rotation ((refined X).injective_edges a) (atCorner W comm x s hs) := by
  have read : offsetWord W comm (insert a s) (Finset.insert_subset ha hs) =
      offsetWord W comm s hs * gen (adj X) a :=
    Finset.noncommProd_insert_of_notMem' _ _ _ _ off
  unfold atCorner
  rw [read,map_mul,mul_inv_rev,action_gen,inv_inv,Equiv.Perm.mul_apply]

private theorem remaining_edge (edges : ∀ a ∈ W, ∃ y,(refined X).edge a x y)
    (s : Finset (Hyperplane X)) (hs : s ⊆ W) (a : Hyperplane X) (ha : a ∈ W) (off : a ∉ s) :
    ∃ y,(refined X).edge a (atCorner W comm x s hs) y := by
  induction s using Finset.induction_on with
  | empty => rw [corner_empty]; exact edges a ha
  | @insert k s hk ih =>
    have hkW := hs (Finset.mem_insert_self k s)
    have hsW := (Finset.subset_insert k s).trans hs
    obtain ⟨y,step⟩ := ih hsW (fun h => off (Finset.mem_insert_of_mem h))
    have diff : k ≠ a := fun h => off (h ▸ Finset.mem_insert_self k s)
    have indep := (refined X).corners k a (comm k hkW a ha diff)
    rw [corner_insert W comm x s hsW k hkW hk]
    exact ⟨_,rotated_preserves ((refined X).injective_edges k) indep step⟩

/-- A family of actual incident edges with pairwise commuting refined
labels determines a cube with exactly those directions and that foot. -/
def ofPositiveDirections (edges : ∀ a ∈ W, ∃ y,(refined X).edge a x y)
    (t : Mask X) : Cube X where
  axes := W
  sheet := t
  point s := atCorner W comm x (s ∩ W) Finset.inter_subset_right
  support s := corner_equal W comm x _ _ (by rw [Finset.inter_assoc,Finset.inter_self])
  edges := by
    intro s hs a ha off
    have hx : s ∩ W = s := Finset.inter_eq_left.mpr hs
    have hy : insert a s ∩ W = insert a s :=
      Finset.inter_eq_left.mpr (Finset.insert_subset ha hs)
    rw [corner_equal W comm x _ hs hx,corner_equal W comm x _ (Finset.insert_subset ha hs) hy,
      corner_insert W comm x s hs a ha off]
    obtain ⟨y,edge⟩ := remaining_edge W comm x edges s hs a ha off
    rw [rotation_eq ((refined X).injective_edges a) (Or.inl edge)]
    exact edge
  comm := comm

theorem of_positive_directions_initial (edges : ∀ a ∈ W, ∃ y,(refined X).edge a x y)
    (t : Mask X) : (ofPositiveDirections W comm x edges t).corner ∅ = (x,t) := by
  apply Prod.ext
  · change atCorner W comm x (∅ ∩ W) Finset.inter_subset_right = x
    exact (corner_equal W comm x _ (Finset.empty_subset _) (Finset.empty_inter _)).trans (corner_empty W comm x)
  · simp only [corner,bits_empty,add_zero,ofPositiveDirections]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.of_positive_directions_initial
