import WNGeometryCutPairActions

/-! A translate that separates a cyclic pole pair is a two-sided
crossing. Each complementary component contains exactly one of
the two other poles, and all four open corners are nonempty. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

def TwoSides (p q a b:X) :=
  b∉connectedComponentIn ({p,q}:Set X)ᶜ a ∧
    connectedComponentIn ({p,q}:Set X)ᶜ a ∪ connectedComponentIn ({p,q}:Set X)ᶜ b=({p,q}:Set X)ᶜ

private theorem meets_other {p q a b:X} (dis:Disjoint ({a,b}:Set X) {p,q})
    (sides:∀x∈({p,q}:Set X)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x) ∧ q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x))
    (cross:q∉connectedComponentIn ({a,b}:Set X)ᶜ p) (x:X) (hx:x∈({p,q}:Set X)ᶜ) :
    a∈connectedComponentIn ({p,q}:Set X)ᶜ x ∨ b∈connectedComponentIn ({p,q}:Set X)ᶜ x := by
  classical
  let Y:=({p,q}:Set X)ᶜ; let U:=connectedComponentIn Y x
  have closed:closure U∩Y⊆U := by
    have i:U⊆closure U∩Y := fun t h=>⟨subset_closure h,connectedComponentIn_subset _ _ h⟩
    exact (isPreconnected_connectedComponentIn.subset_closure i inter_subset_left).subset_connectedComponentIn
      (i (mem_connectedComponentIn hx)) inter_subset_right
  by_contra! miss
  apply cross
  have clear:closure U⊆({a,b}:Set X)ᶜ := by
    intro z hz inside; have zy:z∈Y := Set.disjoint_left.mp dis inside
    have zU:=closed ⟨hz,zy⟩
    rcases inside with inside|inside
    · exact miss.1 (inside ▸ zU)
    · exact miss.2 ((show z=b from inside) ▸ zU)
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (sides x hx).1 clear (sides x hx).2

theorem cross_sides {p q a b:X} (dis:Disjoint ({a,b}:Set X) {p,q})
    (cut:¬IsPreconnected ({p,q}:Set X)ᶜ)
    (sides:∀x∈({p,q}:Set X)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x) ∧ q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x))
    (cross:q∉connectedComponentIn ({a,b}:Set X)ᶜ p) : TwoSides p q a b := by
  let Y:=({p,q}:Set X)ᶜ
  have union:connectedComponentIn Y a∪connectedComponentIn Y b=Y := by
    apply Subset.antisymm (union_subset (connectedComponentIn_subset ..) (connectedComponentIn_subset ..))
    intro x hx
    rcases meets_other dis sides cross x hx with hit|hit
    · left; rw [←connectedComponentIn_eq hit]; exact mem_connectedComponentIn hx
    · right; rw [←connectedComponentIn_eq hit]; exact mem_connectedComponentIn hx
  refine ⟨fun together=>?_,union⟩
  have eq:=connectedComponentIn_eq together
  rw [←eq,union_self] at union
  apply cut; change IsPreconnected Y; rw [←union]; exact isPreconnected_connectedComponentIn

theorem four_open_corners [LocallyConnectedSpace X] [T1Space X] {p q a b:X}
    (dis:Disjoint ({a,b}:Set X) {p,q})
    (sides:∀x∈({p,q}:Set X)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x) ∧ q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x))
    (u:X) (hu:u∈({a,b}:Set X)) (v:X) (hv:v∈({p,q}:Set X)) :
    (connectedComponentIn ({p,q}:Set X)ᶜ u ∩ connectedComponentIn ({a,b}:Set X)ᶜ v).Nonempty := by
  have uy:u∈({p,q}:Set X)ᶜ := Set.disjoint_left.mp dis hu
  have vz:v∈({a,b}:Set X)ᶜ := Set.disjoint_left.mp dis.symm hv
  have toward:v∈closure (connectedComponentIn ({p,q}:Set X)ᶜ u) := by
    rcases hv with rfl|h
    · exact (sides u uy).1
    · exact (show v=q from h) ▸ (sides u uy).2
  have op:IsOpen (connectedComponentIn ({a,b}:Set X)ᶜ v) := ((Set.finite_singleton b).insert a).isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨z,hz,hz'⟩:=mem_closure_iff.mp toward _ op (mem_connectedComponentIn vz)
  exact ⟨z,hz',hz⟩

#print axioms cross_sides
#print axioms four_open_corners
end WellNestedWordProblem.Geometry.RayBoundary
