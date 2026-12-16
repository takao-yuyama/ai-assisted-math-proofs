import WNGeometryPeriodicSides

/-! For a pair of rational poles, every complementary component
accumulates on both points. Three distinct complementary components
therefore prevent any disjoint pair from separating the poles. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Topology
variable {X:Type} [TopologicalSpace X]

private theorem multiples_preserve (f:X≃ₜX) (D:Set X) (n:Nat) (eq:(f^n) '' D=D)
    {x:X} (inside:x∈D) (k:Nat) : (f^(n*k)) x∈D := by
  induction k with
  | zero => simpa using inside
  | succ k ih =>
    have h:(f^n) ((f^(n*k)) x)∈D := eq ▸ mem_image_of_mem (f^n) ih
    rw [Nat.mul_succ,Nat.add_comm (n*k) n,pow_add,Homeomorph.mul_apply]; exact h

theorem both_poles_in_closure [CompactSpace X] [T2Space X] [LocallyConnectedSpace X] [ConnectedSpace X]
    (f:X≃ₜX) (p q:X) (different:p≠q) (fixed:f p=p) (repels:f q=q)
    (forward:∀x,x≠q → ∀U:Set X,IsOpen U → p∈U → ∃N:Nat,∀n,N≤n → (f^n) x∈U)
    (back:∀x,x≠p → ∀U:Set X,IsOpen U → q∈U → ∃N:Nat,∀n,N≤n → (f⁻¹^n) x∈U)
    {x:X} (orig:x∈({p,q}:Set X)ᶜ) :
    p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x) ∧ q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x) := by
  let D := connectedComponentIn ({p,q}:Set X)ᶜ x
  have inside:x∈D := mem_connectedComponentIn orig
  obtain ⟨n,pos,eq⟩ := periodic_component f p q different fixed repels forward back orig
  have inverse : (f⁻¹^n) '' D=D := by
    change (f^n) '' D=D at eq; rw [inv_pow]
    change (f^n).symm '' D=D
    conv_lhs => rw [←eq]
    rw [(f^n).image_symm,(f^n).preimage_image]
  have ne : x≠p ∧ x≠q := by simpa using orig
  constructor
  · apply mem_closure_iff.mpr
    intro U op pU; obtain ⟨K,beyond⟩ := forward x ne.2 U op pU
    exact ⟨_,beyond (n*K) (Nat.le_mul_of_pos_left _ pos),multiples_preserve f D n eq inside K⟩
  · apply mem_closure_iff.mpr
    intro U op qU; obtain ⟨K,beyond⟩ := back x ne.1 U op qU
    exact ⟨_,beyond (n*K) (Nat.le_mul_of_pos_left _ pos),multiples_preserve f⁻¹ D n inverse inside K⟩

theorem connected_across_disjoint_pair {p q a b:X}
    (ap:a≠p) (aq:a≠q) (bp:b≠p) (bq:b≠q)
    (sides:∀x∈({p,q}:Set X)ᶜ, p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x) ∧
        q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ x))
    (x y z:X) (hx:x∈({p,q}:Set X)ᶜ) (hy:y∈({p,q}:Set X)ᶜ) (hz:z∈({p,q}:Set X)ᶜ)
    (xy:connectedComponentIn ({p,q}:Set X)ᶜ x≠connectedComponentIn ({p,q}:Set X)ᶜ y)
    (xz:connectedComponentIn ({p,q}:Set X)ᶜ x≠connectedComponentIn ({p,q}:Set X)ᶜ z)
    (yz:connectedComponentIn ({p,q}:Set X)ᶜ y≠connectedComponentIn ({p,q}:Set X)ᶜ z) :
    q∈connectedComponentIn ({a,b}:Set X)ᶜ p := by
  classical
  let Y := ({p,q}:Set X)ᶜ
  let comp (w:X) := connectedComponentIn Y w
  have shared (u v w:X) (um:w∈comp u) (vm:w∈comp v) : comp u=comp v :=
    (connectedComponentIn_eq um).trans (connectedComponentIn_eq vm).symm
  have avoid {u v:X} (uv:comp u≠comp v) (ua:a∉comp u) (va:a∉comp v) :
      (a∉comp u ∧ b∉comp u) ∨ (a∉comp v ∧ b∉comp v) := by
    by_cases bu:b∈comp u
    · exact Or.inr ⟨va,fun bv=>uv (shared u v b bu bv)⟩
    · exact Or.inl ⟨ua,bu⟩
  have candidate : ∃u∈Y,a∉comp u ∧ b∉comp u := by
    by_cases ax:a∈comp x
    · have ay:a∉comp y := fun h=>xy (shared x y a ax h)
      have az:a∉comp z := fun h=>xz (shared x z a ax h)
      rcases avoid (u:=y) (v:=z) yz ay az with h|h
      · exact ⟨y,hy,h⟩
      · exact ⟨z,hz,h⟩
    · by_cases ay:a∈comp y
      · have az:a∉comp z := fun h=>yz (shared y z a ay h)
        rcases avoid (u:=x) (v:=z) xz ax az with h|h
        · exact ⟨x,hx,h⟩
        · exact ⟨z,hz,h⟩
      · rcases avoid (u:=x) (v:=y) xy ax ay with h|h
        · exact ⟨x,hx,h⟩
        · exact ⟨y,hy,h⟩
  obtain ⟨w,wY,alpha,beta⟩ := candidate
  have compactBack : closure (comp w) ∩ Y ⊆ comp w := by
    have lies : comp w ⊆ closure (comp w) ∩ Y := fun t h=>⟨subset_closure h,connectedComponentIn_subset _ _ h⟩
    have pc := isPreconnected_connectedComponentIn.subset_closure lies inter_subset_left
    exact pc.subset_connectedComponentIn (lies (mem_connectedComponentIn wY)) inter_subset_right
  have clear : closure (comp w)⊆({a,b}:Set X)ᶜ := by
    intro t h; simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff]; rintro (rfl|rfl)
    · exact alpha (compactBack ⟨h,by simpa [Y] using And.intro ap aq⟩)
    · exact beta (compactBack ⟨h,by simpa [Y] using And.intro bp bq⟩)
  have poles := sides w wY
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn poles.1 clear poles.2

#print axioms connected_across_disjoint_pair
end WellNestedWordProblem.Geometry.RayBoundary
