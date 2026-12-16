import WNGeometryPoleOrbits

/-! All translates of a complementary component of a multivalent pole
pair are compatible. Disjoint pairs do not separate each other's
endpoints. Coincident pairs permute their components. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

def ThreeComponents (p q:X) := ∃x y z:X, x∈({p,q}:Set X)ᶜ ∧ y∈({p,q}:Set X)ᶜ ∧ z∈({p,q}:Set X)ᶜ ∧
  connectedComponentIn ({p,q}:Set X)ᶜ x≠connectedComponentIn ({p,q}:Set X)ᶜ y ∧
  connectedComponentIn ({p,q}:Set X)ᶜ x≠connectedComponentIn ({p,q}:Set X)ᶜ z ∧
  connectedComponentIn ({p,q}:Set X)ᶜ y≠connectedComponentIn ({p,q}:Set X)ᶜ z

theorem component_orbit_compatible (f:X≃ₜX) (p q:X) {u:X} (hu:u∈({p,q}:Set X)ᶜ)
    (orbit:f '' ({p,q}:Set X)={p,q} ∨ Disjoint (f '' ({p,q}:Set X)) {p,q})
    (sides:∀x∈({p,q}:Set X)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x) ∧ q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x))
    (three:ThreeComponents p q) :
    Compatible (connectedComponentIn ({p,q}:Set X)ᶜ u) (f '' connectedComponentIn ({p,q}:Set X)ᶜ u) := by
  classical
  let P:=({p,q}:Set X)
  have image1 : f '' P={f p,f q} := by simp [P]
  rw [f.image_connectedComponentIn hu,f.image_compl]
  rcases orbit with same|separate
  · rw [same]
    by_cases equal:connectedComponentIn Pᶜ u=connectedComponentIn Pᶜ (f u)
    · exact Or.inr (Or.inl equal.subset)
    · left; apply Set.disjoint_left.mpr
      intro z h k; exact equal ((connectedComponentIn_eq h).trans (connectedComponentIn_eq k).symm)
  · have dis:Disjoint ({f p,f q}:Set X) P := image1 ▸ separate
    have none (t:X) (ht:t∈P) (y:X) (hy:y∈P) : f t≠y := fun eq=>Set.disjoint_left.mp separate (mem_image_of_mem f ht) (eq ▸ hy)
    have pp:=none p (by simp [P]) p (by simp [P])
    have pq:=none p (by simp [P]) q (by simp [P])
    have qp:=none q (by simp [P]) p (by simp [P])
    have qq:=none q (by simp [P]) q (by simp [P])
    rcases three with ⟨l,r,s,hl,hr,hs,lr,ls,rs⟩
    have across {a b:X} (ap:a≠p) (aq:a≠q) (bp:b≠p) (bq:b≠q) :
        q∈connectedComponentIn ({a,b}:Set X)ᶜ p :=
      connected_across_disjoint_pair ap aq bp bq sides l r s hl hr hs lr ls rs
    have left := across pp pq qp qq
    have np (y x:X) (ne:f x≠y) : f.symm y≠x := fun eq=>ne ((congrArg f eq).symm.trans (f.apply_symm_apply y))
    have right := across (np p p pp) (np p q qp) (np q p pq) (np q q qq)
    let Q := ({f.symm p,f.symm q}:Set X)
    have pQ:p∈Qᶜ := by simpa [Q] using And.intro (np p p pp).symm (np q p pq).symm
    have mapped : f q∈f '' connectedComponentIn Qᶜ p := mem_image_of_mem f right
    rw [f.image_connectedComponentIn pQ,f.image_compl,show f '' Q=P by simp [Q,P]] at mapped
    change Compatible (connectedComponentIn Pᶜ u) (connectedComponentIn (f '' P)ᶜ (f u))
    rw [image1]
    exact component_compatible left mapped (fun x hx=>(sides x hx).1)

#print axioms component_orbit_compatible
end WellNestedWordProblem.Geometry.RayBoundary
