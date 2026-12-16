import WNGeometryFiniteCutQuotient

/-! For any two boundary points separated by only finitely many singleton
cuts, just finitely many elements can put them on opposite sides of a
wandering global-cut wall. The count includes the cases where one of
the points lands at the cut point itself. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X H:Type} [TopologicalSpace X] [Group H]

private theorem separator_of_flip {p:X} (A:SingletonCut p) (x y:X)
    (cross:¬(x∈A.rightᶜ ↔ y∈A.rightᶜ)):p∈insert x (insert y (singletonSeparators x y)):=by
  classical
  by_cases ex:p=x
  · exact Or.inl ex
  right;by_cases ey:p=y
  · exact Or.inl ey
  right
  have go (w:X) (ew:p≠w) (out:w∉A.rightᶜ):w∈A.leftᶜ:=by
    classical
    intro wl
    have wr:w∈A.right:=by simpa using out
    exact ew ((show w=p from (show w∈({p}:Set X) from A.seam ▸ (show w∈A.left∩A.right from ⟨wl,wr⟩))).symm)
  by_cases left:x∈A.rightᶜ
  · exact ⟨A,left,go y ey (fun ry=>cross ⟨fun _=>ry,fun _=>left⟩)⟩
  · have ry:y∈A.rightᶜ:=by by_contra bad;exact cross ⟨fun h=>(left h).elim,fun h=>(bad h).elim⟩
    exact ⟨A.swap,go x ex left,ry⟩

theorem finitely_many_cut_flips (α:H→*X≃ₜX) {p:X} (A:SingletonCut p)
    (wander:∀d:H,α d p=p → d≠1 → Disjoint (α d '' A.rightᶜ) A.rightᶜ) (x y:X)
    (finite:(singletonSeparators x y).Finite):
    {g:H | ¬(α g x∈A.rightᶜ ↔ α g y∈A.rightᶜ)}.Finite:=by
  classical
  let F:=insert x (insert y (singletonSeparators x y))
  let U:=A.rightᶜ
  let C (q z:X):Set H:={g | α g⁻¹ p=q ∧ α g z∈U}
  have unique (q z:X):(C q z).Subsingleton:=by
    rintro g ⟨gq,gu⟩ h ⟨hq,hu⟩
    let k:=g*h⁻¹
    have fix:α k p=p:=by
      rw [show k=g*h⁻¹ from rfl,map_mul,Homeomorph.mul_apply,hq,←gq,map_inv,Homeomorph.inv_apply,Homeomorph.apply_symm_apply]
    have eq:k=1:=by
      by_contra ne
      apply Set.disjoint_left.mp (wander k fix ne) _ gu
      exact ⟨α h z,hu,by rw [show k=g*h⁻¹ from rfl,map_mul,Homeomorph.mul_apply,map_inv,Homeomorph.inv_apply,Homeomorph.symm_apply_apply]⟩
    exact mul_inv_eq_one.mp eq
  have cover:{g:H | ¬(α g x∈U ↔ α g y∈U)}⊆⋃q∈F,(C q x∪C q y):=by
    intro g flip
    let f:=α g
    have point:α g⁻¹ p∈F:=by
      rcases separator_of_flip A (f x) (f y) flip with ex|ey|sep
      · left;rw [map_inv,Homeomorph.inv_apply,ex];exact f.symm_apply_apply x
      · right;left;rw [map_inv,Homeomorph.inv_apply,ey];exact f.symm_apply_apply y
      · right;right
        have push:=mem_image_of_mem f.symm sep
        rw [singletonSeparators_map,f.symm_apply_apply,f.symm_apply_apply] at push
        simpa only [map_inv,Homeomorph.inv_apply] using push
    apply mem_iUnion₂.mpr;refine ⟨_,point,?_⟩
    by_cases go:f x∈U
    · exact Or.inl ⟨rfl,go⟩
    · right;refine ⟨rfl,?_⟩;by_contra no;exact flip ⟨fun t=>(go t).elim,fun t=>(no t).elim⟩
  exact ((finite.insert y).insert x |>.biUnion (fun q _=>(unique q x).finite.union (unique q y).finite)).subset cover

#print axioms finitely_many_cut_flips
end WellNestedWordProblem.Geometry.RayBoundary
