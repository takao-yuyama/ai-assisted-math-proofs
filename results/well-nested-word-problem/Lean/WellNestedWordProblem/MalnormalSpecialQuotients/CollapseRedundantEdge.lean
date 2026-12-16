import WellNestedWordProblem.MalnormalSpecialQuotients.InfiniteEdgeValence
import WellNestedWordProblem.MalnormalSpecialQuotients.OneEdgeCombination

/-! In the remaining one-orbit case with infinite edge group,
an inclusion onto the full endpoint stabilizer is redundant.
All vertices in the other endpoint orbit then coincide. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph MulAction
variable {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V}

theorem collapsed_infinite_single_edge_fixes_marked_vertex
    (tree : X.IsTree) {u v : V} (edge : X.Adj u v)
    (oneOrbit : ∀ x y,X.Adj x y → Cross G u v x y)
    (large : Infinite (edgeGroup G u v)) (collapsed : edgeGroup G u v=stabilizer G v)
    (apart : ∀ g : G,Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G u v) :
    ∀ g : G,g • u=u := by
  have otherOrbit : v∉orbit G u := by
    rintro ⟨g,move⟩
    change g • u=v at move
    let K := edgeGroup G u v
    let J := K.map (MulAut.conj g).toMonoidHom
    have read : edgeGroup G (g • u) (g • v)=J := edge_group_translate g u v
    have full : K=stabilizer G v := collapsed
    have below : J≤K := by
      rw [←read,move,full]
      exact inf_le_left
    let e := K.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
    let _ : Infinite K := large
    have big : Infinite J := Infinite.of_injective e e.injective
    have together : Infinite (K⊓J : Subgroup G) := (inf_eq_right.mpr below).symm ▸ big
    have fixed : g • u=u := (apart g together).1
    exact edge.ne (fixed.symm.trans move)
  have unmarked (g : G) : g • v∉orbit G u := by
    rintro ⟨h,eq⟩
    change h • u=g • v at eq
    exact otherOrbit ⟨g⁻¹*h,by change (g⁻¹*h) • u=v; rw [mul_smul,eq,inv_smul_smul]⟩
  have adjacent_to_marked {x y : V} (inside : x∈orbit G u) (step : X.Adj x y) : y∉orbit G u := by
    obtain ⟨g,⟨_,e⟩|⟨_,e⟩⟩ := oneOrbit x y step
    · exact e ▸ unmarked g
    · exact (unmarked g (e.symm ▸ inside)).elim
  have adjacent_to_unmarked {x y : V} (outside : x∉orbit G u) (step : X.Adj x y) :
      ∃ g : G,g • v=x ∧ g • u=y := by
    obtain ⟨g,⟨l,_⟩|⟨l,r⟩⟩ := oneOrbit x y step
    · exact (outside ⟨g,l⟩).elim
    · exact ⟨g,r,l⟩
  have unique {x a b : V} (outside : x∉orbit G u) (xa : X.Adj x a) (xb : X.Adj x b) : a=b := by
    obtain ⟨g,hg,rfl⟩ := adjacent_to_unmarked outside xa
    obtain ⟨h,hh,rfl⟩ := adjacent_to_unmarked outside xb
    have relative : (g⁻¹*h)∈stabilizer G v := by
      change (g⁻¹*h) • v=v
      rw [mul_smul,hh,←hg,inv_smul_smul]
    rw [←collapsed] at relative
    have fixed : (g⁻¹*h) • u=u := relative.1
    rw [mul_smul] at fixed
    exact ((inv_smul_eq_iff.mp fixed).symm)
  have same {x y : V} (hx : x∈orbit G u) (hy : y∈orbit G u) : x=y := by
    obtain ⟨p,simple,_⟩ := tree.connected.exists_path_of_dist x y
    cases p with
    | nil => rfl
    | cons first tail =>
      have out := adjacent_to_marked hx first
      cases tail with
      | nil => exact (out hy).elim
      | cons second rest =>
        have twice := unique out first.symm second
        have nodup := simple.support_nodup
        simp only [Walk.support_cons,List.nodup_cons] at nodup
        exact (nodup.1 (by simp [twice,Walk.start_mem_support])).elim
  intro g
  exact same ⟨g,rfl⟩ (mem_orbit_self u)

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

namespace WellNestedWordProblem.MalnormalSpecialQuotients

open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

theorem single_edge_virtual_model_of_collapsed_infinite_edge
    {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V} (tree : X.IsTree)
    {u v : V} (edge : X.Adj u v) (oneOrbit : ∀ x y,X.Adj x y → Cross G u v x y)
    (large : Infinite (edgeGroup G u v)) (collapsed : edgeGroup G u v=MulAction.stabilizer G v)
    (apart : ∀ g : G,Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G u v)
    (model : VirtualFiniteSpecialModel (MulAction.stabilizer G u)) : VirtualFiniteSpecialModel G := by
  have all := collapsed_infinite_single_edge_fixes_marked_vertex tree edge oneOrbit large collapsed apart
  have top : MulAction.stabilizer G u=⊤ := by
    ext g
    exact ⟨fun _=>Subgroup.mem_top _,fun _=>all g⟩
  exact model_transport Subgroup.topEquiv (top ▸ model)

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.single_edge_virtual_model_of_collapsed_infinite_edge
