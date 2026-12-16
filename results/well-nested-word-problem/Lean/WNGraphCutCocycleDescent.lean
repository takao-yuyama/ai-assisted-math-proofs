import WNGraphFiniteCuts

/-! A finite cut in a quotient graph cannot have an infinite side
lifting bijectively to a component in a one-ended cover. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {X Y : Type} {D : SimpleGraph X} {E : SimpleGraph Y}

/-- A set closed under lifting edges inside a connected side projects
onto that side as soon as it contains one lift. -/
theorem surjOn_of_lift_closed_on_side
    (π : D →g E) (edgeLift : ∀ {x : X} {y : Y}, E.Adj (π x) y → ∃ z, D.Adj x z ∧ π z = y)
    {S : Set Y} {U : Set X} {u : X} (start : u ∈ U) (image : π u ∈ S)
    (side : (E.induce S).Preconnected)
    (stable : ∀ {x y}, D.Adj x y → x ∈ U → π y ∈ S → y ∈ U) :
    Set.SurjOn π U S := by
  have lift {b c : S} (p : (E.induce S).Walk b c) (x : X) (hx : x ∈ U)
      (base : π x = b.val) : ∃ y ∈ U, π y = c.val := by
    induction p generalizing x with
    | nil => exact ⟨x,hx,base⟩
    | @cons b d c adj rest ih =>
      have first : E.Adj (π x) d.val := base.symm ▸ adj
      obtain ⟨y,xy,hy⟩ := edgeLift first
      exact ih y (stable xy hx (hy.symm ▸ d.property)) hy
  intro y hy
  obtain ⟨p⟩ := side ⟨π u,image⟩ ⟨y,hy⟩
  exact lift p u start rfl

/-- When a potential is constant along lifted edges in a connected
infinite side, its level at any point over that side is infinite. -/
theorem infinite_level_of_constant_on_side
    (π : D →g E) (edgeLift : ∀ {x : X} {y : Y}, E.Adj (π x) y → ∃ z, D.Adj x z ∧ π z = y)
    {S : Set Y} (infinite : S.Infinite) (side : (E.induce S).Preconnected)
    {B : Type} (height : X → B) {u : X} (image : π u ∈ S)
    (constant : ∀ {x y}, D.Adj x y → π x ∈ S → π y ∈ S → height x = height y) :
    {x | height x = height u}.Infinite := by
  let U : Set X := {x | π x ∈ S ∧ height x = height u}
  have onto : Set.SurjOn π U S :=
    surjOn_of_lift_closed_on_side π edgeLift ⟨image,rfl⟩ image side
      (fun adj hx hy => ⟨hy,(constant adj hx.1 hy).symm.trans hx.2⟩)
  exact (show U.Infinite from fun small => infinite (small.of_surjOn π onto)).mono (fun _ hx => hx.2)

/-- If a function on the covering graph is constant along lifts of
edges inside an infinite connected side, it cannot distinguish all
vertices of each fiber. Otherwise one level over the side gives a
finite cut of the covering graph. -/
theorem FiniteCut.not_fiber_separated_by_constant_on_side
    [D.LocallyFinite] (connected : D.Preconnected) (oneEnd : Subsingleton D.end)
    (π : D →g E) (onto : Function.Surjective π)
    (edgeLift : ∀ {x : X} {y : Y}, E.Adj (π x) y → ∃ z, D.Adj x z ∧ π z = y)
    {S : Set Y} (cut : FiniteCut E S) (side : (E.induce S).Preconnected)
    {B : Type} (height : X → B)
    (constant : ∀ {x y}, D.Adj x y → π x ∈ S → π y ∈ S → height x = height y)
    (fiberSeparated : ∀ {x y}, π x = π y → height x = height y → x = y) : False := by
  obtain ⟨b,hb⟩ := cut.leftInfinite.nonempty
  obtain ⟨u,hu⟩ := onto b
  let U : Set X := {x | π x ∈ S ∧ height x = height u}
  have stable {x y : X} (adj : D.Adj x y) (hx : x ∈ U) (hy : π y ∈ S) : y ∈ U :=
    ⟨hy,(constant adj hx.1 hy).symm.trans hx.2⟩
  have image : π u ∈ S := hu.symm ▸ hb
  have into : Set.SurjOn π U S :=
    surjOn_of_lift_closed_on_side π edgeLift ⟨image,rfl⟩ image side (fun adj hx hy => stable adj hx hy)
  have other : Set.SurjOn π Uᶜ Sᶜ := by
    intro y hy
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x,fun inside => hy (hx ▸ inside.1),hx⟩
  let F := {x ∈ U | π x ∈ frontier E S}
  have finiteF : F.Finite := cut.finiteFrontier.of_injOn
    (fun _ hx => hx.2) (fun _ hx _ hy eq => fiberSeparated eq (hx.1.2.trans hy.1.2.symm))
  have hits {x y : X} (adj : D.Adj x y) (hx : x ∈ U) (hy : y ∉ U) : x ∈ F := by
    have out : π y ∉ S := fun h => hy (stable adj hx h)
    exact ⟨hx,FiniteCut.crossing_mem (π.map_adj adj) (fun h => out (h.mp hx.1))⟩
  have finiteFrontier : (frontier D U).Finite := by
    apply (finiteF.union (finiteF.biUnion (fun z _ => Set.toFinite (D.neighborSet z)))).subset
    rintro x ⟨y,adj,crosses⟩
    by_cases hx : x ∈ U
    · exact Or.inl (hits adj hx (fun hy => crosses ⟨fun _ => hy,fun _ => hx⟩))
    · have hy : y ∈ U := by
        by_contra hy
        exact crosses ⟨fun hx' => (hx hx').elim,fun hy' => (hy hy').elim⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨y,hits adj.symm hy hx,adj.symm⟩)
  have lifted : FiniteCut D U := ⟨fun h => cut.leftInfinite (h.of_surjOn π into),
    fun h => cut.rightInfinite (h.of_surjOn π other),finiteFrontier⟩
  obtain ⟨p,q,ne⟩ := (nontrivial_end_of_finite_cut connected lifted).exists_pair_ne
  exact ne (oneEnd.elim p q)

end WellNestedWordProblem.GraphEnds
