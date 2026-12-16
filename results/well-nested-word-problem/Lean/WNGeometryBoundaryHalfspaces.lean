import WNGeometryMultiband

/-! Halfspaces defined by complementary components of two inseparable
pole pairs are compatible in all four possible positions. The proof
uses connectedness of the actual closed complementary components. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

def Compatible (S T:Set X) := Disjoint S T ∨ S⊆T ∨ T⊆S ∨ S∪T=univ

private theorem reunite {Y:Set X} {u v z:X} (zu:z∈connectedComponentIn Y u) (zv:z∈connectedComponentIn Y v) :
    connectedComponentIn Y u=connectedComponentIn Y v := (connectedComponentIn_eq zu).trans (connectedComponentIn_eq zv).symm

private theorem if_no_pole {p q:X} {S:Set X} {v:X} (connected:IsPreconnected S)
    (miss:S⊆({p,q}:Set X)ᶜ) : Disjoint S (connectedComponentIn ({p,q}:Set X)ᶜ v) ∨ S⊆connectedComponentIn ({p,q}:Set X)ᶜ v := by
  classical
  by_cases dis:Disjoint S (connectedComponentIn ({p,q}:Set X)ᶜ v)
  · exact Or.inl dis
  · obtain ⟨z,zs,zv⟩ := Set.not_disjoint_iff.mp dis
    exact Or.inr ((connectedComponentIn_eq zv).symm ▸ connected.subset_connectedComponentIn zs miss)

theorem component_compatible {p q a b u v:X}
    (linkPQ:q∈connectedComponentIn ({a,b}:Set X)ᶜ p)
    (linkAB:b∈connectedComponentIn ({p,q}:Set X)ᶜ a)
    (sides:∀x∈({p,q}:Set X)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x)) :
    Compatible (connectedComponentIn ({p,q}:Set X)ᶜ u) (connectedComponentIn ({a,b}:Set X)ᶜ v) := by
  classical
  let Y := ({p,q}:Set X)ᶜ; let Z:=({a,b}:Set X)ᶜ
  let U := connectedComponentIn Y u; let V:=connectedComponentIn Z v
  have pc : IsPreconnected U := isPreconnected_connectedComponentIn
  have qc : IsPreconnected V := isPreconnected_connectedComponentIn
  have sameAB : a∈U ↔ b∈U := by
    constructor
    · intro au; rw [show U=connectedComponentIn Y a from connectedComponentIn_eq au]; exact linkAB
    · intro bu; rw [show U=connectedComponentIn Y a from reunite bu linkAB]
      exact mem_connectedComponentIn ((connectedComponentIn_nonempty_iff.mp ⟨b,linkAB⟩))
  have samePQ : p∈V ↔ q∈V := by
    constructor
    · intro pv; rw [show V=connectedComponentIn Z p from connectedComponentIn_eq pv]; exact linkPQ
    · intro qv; rw [show V=connectedComponentIn Z p from reunite qv linkPQ]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨q,linkPQ⟩)
  by_cases au:a∈U
  · by_cases pv:p∈V
    · right; right; right
      apply eq_univ_of_forall; intro x
      by_cases xu:x∈U
      · exact Or.inl xu
      · right
        rcases eq_or_ne x p with rfl|np
        · exact pv
        rcases eq_or_ne x q with rfl|nq
        · exact samePQ.mp pv
        have xY:x∈Y := by simpa [Y] using And.intro np nq
        let L := connectedComponentIn Y x
        have xL:x∈L := mem_connectedComponentIn xY
        have out:Disjoint L U := by
          apply Set.disjoint_left.mpr; intro t tl tu; exact xu ((show L=U from reunite tl tu) ▸ xL)
        have subset: L⊆Z := by
          intro t ht; change t∉({a,b}:Set X); simp only [mem_insert_iff,mem_singleton_iff]; rintro (rfl|rfl)
          · exact Set.disjoint_left.mp out ht au
          · exact Set.disjoint_left.mp out ht (sameAB.mp au)
        let W:=L∪{p}
        have connected : IsPreconnected W := isPreconnected_connectedComponentIn.subset_closure
          (s:=L) subset_union_left (union_subset subset_closure (singleton_subset_iff.mpr (sides x xY)))
        have pW:p∈W := Or.inr rfl
        have sub:W⊆Z := union_subset subset (singleton_subset_iff.mpr (connectedComponentIn_subset Z v pv))
        change x∈V
        rw [show V=connectedComponentIn Z p from connectedComponentIn_eq pv]
        exact connected.subset_connectedComponentIn pW sub (Or.inl xL)
    · have avoid:V⊆Y := by
        intro t ht; change t∉({p,q}:Set X); simp only [mem_insert_iff,mem_singleton_iff]; rintro (rfl|rfl)
        · exact pv ht
        · exact pv (samePQ.mpr ht)
      rcases if_no_pole qc avoid (v:=u) with dis|sub
      · exact Or.inl dis.symm
      · exact Or.inr (Or.inr (Or.inl sub))
  · have avoid:U⊆Z := by
      intro t ht; change t∉({a,b}:Set X); simp only [mem_insert_iff,mem_singleton_iff]; rintro (rfl|rfl)
      · exact au ht
      · exact au (sameAB.mpr ht)
    rcases if_no_pole pc avoid (v:=v) with dis|sub
    · exact Or.inl dis
    · exact Or.inr (Or.inl sub)

#print axioms component_compatible
end WellNestedWordProblem.Geometry.RayBoundary
