import WellNestedWordProblem.MalnormalSpecialQuotients.EmbeddedCarrierThickenings
import WellNestedWordProblem.MalnormalSpecialQuotients.BasedIntersectionCover

/-! Finite based cover requirements can be combined while preserving
one specified subgroup. This applies to embedded neighbourhoods
and to connected intersections with one fixed carrier. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section
variable {G W I J : Type} [Group G] [MulAction G W]

theorem saturated_cover_for_no_short_carrier_moves [Finite I] {D : Distance W}
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (w : W) (R : ℕ), {x | D.d x w≤R}.Finite)
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P : Subgroup G) (u : I→W) (R : ℕ) (sep : SubsetSeparable ((P : Set G)*(P : Set G))) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ∀ g∈saturation P N, ∀ x∈orbitBank P u, ∀ y∈orbitBank P u, D.d x (g • y)≤R → g∈P := by
  obtain ⟨S,finite,v,read⟩ := finite_orbit_bank_for_thickening isometric proper P u R
  let _ : Finite S := finite
  obtain ⟨N,_,test⟩ := finite_cover_for_embedded_orbit_bank free P v sep
    (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G))
  refine ⟨N,?_⟩
  intro g hg x hx y hy close
  have y' : y∈orbitBank P v := read.symm ▸
    (show y∈Superconvex.neighborhood D (orbitBank P u) R from ⟨y,hy,(D.refl _).le.trans (Nat.zero_le _)⟩)
  have gy : g • y∈orbitBank P v := read.symm ▸
    (show g • y∈Superconvex.neighborhood D (orbitBank P u) R from ⟨x,hx,(D.symm _ _).le.trans close⟩)
  exact test g hg (g • y) gy y y' rfl

private theorem preserve_in_finitely_many_saturations [Finite J]
    (P : J→Subgroup G) (N : J→FiniteIndexNormalSubgroup G)
    (coreGroup given : Subgroup G) [given.FiniteIndex]
    (within : coreGroup≤given) (each : ∀ j, coreGroup≤P j) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ coreGroup≤K ∧ K≤given ∧
      ∀ j, K≤saturation (P j) (N j) := by
  let U : Subgroup G := ⨅ j, saturation (P j) (N j)
  let _ : U.FiniteIndex := Subgroup.finiteIndex_iInf (fun _ => inferInstance)
  let K := given ⊓ U
  refine ⟨K,inferInstance,le_inf within ?_,inf_le_left,?_⟩
  · exact le_iInf (fun j => (each j).trans (subgroup_le_saturation (P j) (N j)))
  · intro j
    exact (inf_le_right : K≤U).trans (iInf_le _ j)

theorem simultaneous_based_neighborhoods [Finite J] {D : Distance W} (I : J→Type) [∀ j, Finite (I j)]
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (w : W) (R : ℕ), {x | D.d x w≤R}.Finite)
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P : J→Subgroup G) (u : ∀ j, I j→W) (R : J→ℕ)
    (sep : ∀ j, SubsetSeparable ((P j : Set G)*(P j : Set G)))
    (coreGroup given : Subgroup G) [given.FiniteIndex]
    (within : coreGroup≤given) (each : ∀ j, coreGroup≤P j) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ coreGroup≤K ∧ K≤given ∧
      ∀ (j : J) (k : G), k∈K → ∀ x∈orbitBank (P j) (u j), ∀ y∈orbitBank (P j) (u j),
        D.d x (k • y)≤R j → k∈P j := by
  classical
  choose N tests using fun j => saturated_cover_for_no_short_carrier_moves isometric proper free
    (P j) (u j) (R j) (sep j)
  obtain ⟨K,fK,keep,below,saturated⟩ :=
    preserve_in_finitely_many_saturations P N coreGroup given within each
  exact ⟨K,fK,keep,below,fun j k hk => tests j k (saturated j hk)⟩

/-- Conditions on finitely many actual based transporters can be
imposed in one cover, retaining any group contained in all of the
specified first stabilizers. The conditions persist in refinements. -/
theorem simultaneous_based_transport_factorizations [Finite J]
    (F H : J→Type) [∀ j, Finite (F j)] [∀ j, Finite (H j)]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P Q : J→Subgroup G) (u : ∀ j, F j→W) (v : ∀ j, H j→W)
    (sep : ∀ j, SubsetSeparable ((P j : Set G)*(Q j : Set G)))
    (coreGroup given : Subgroup G) [given.FiniteIndex]
    (within : coreGroup≤given) (each : ∀ j, coreGroup≤P j) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ coreGroup≤K ∧ K≤given ∧
      ∀ j (g : G), g∈K → (orbitBank (P j) (u j)∩g • orbitBank (Q j) (v j)).Nonempty →
        g∈(P j : Set G)*(Q j : Set G) := by
  classical
  choose N _ tested using fun j => finite_cover_for_based_translates free (P j) (Q j)
    (u j) (v j) (sep j) (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G))
  obtain ⟨K,idx,keep,below,saturated⟩ := preserve_in_finitely_many_saturations P N
    coreGroup given within each
  refine ⟨K,idx,keep,below,?_⟩
  intro j g hg meeting
  obtain ⟨x,hx,y,hy,read⟩ := meeting
  obtain ⟨p,q,eq⟩ := tested j g (saturated j hg) x hx y hy read
  exact Set.mem_mul.mpr ⟨p.val,p.property,q.val,q.property,eq⟩

theorem simultaneous_connected_based_intersections [Finite I] [Finite J]
    (F : J→Type) [∀ j, Finite (F j)] (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P : Subgroup G) (Q : J→Subgroup G) (u : I→W) (v : ∀ j, F j→W)
    (X : SimpleGraph W) (connected : ∀ j, (X.induce (orbitBank P u∩orbitBank (Q j) (v j))).Preconnected)
    (sep : ∀ j, SubsetSeparable ((P : Set G)*(Q j : Set G)))
    (given : Subgroup G) [given.FiniteIndex] (within : P≤given) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ P≤K ∧ K≤given ∧
      letI := MulAction.compHom W K.subtype
      let z := vertex (V := W) K
      ∀ j, ((X.map z).induce (z '' orbitBank P u∩z '' orbitBank (Q j) (v j))).Preconnected := by
  classical
  choose N _ tested using fun j => finite_cover_for_based_intersection free
    P (Q j) u (v j) (sep j) (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G))
  obtain ⟨K,fK,keep,below,saturated⟩ :=
    preserve_in_finitely_many_saturations (fun _ : J => P) N P given within (fun _ => le_rfl)
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  refine ⟨K,fK,keep,below,?_⟩
  change ∀ j : J, ((X.map z).induce (z '' orbitBank P u∩z '' orbitBank (Q j) (v j))).Preconnected
  intro j
  have equals : z '' orbitBank P u∩z '' orbitBank (Q j) (v j)=
      z '' (orbitBank P u∩orbitBank (Q j) (v j)) := tested j K keep (saturated j)
  change ((X.map z).induce (z '' orbitBank P u∩z '' orbitBank (Q j) (v j))).Preconnected
  rw [equals]
  exact projected_induced_preconnected z (connected j)

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.simultaneous_based_neighborhoods
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.simultaneous_connected_based_intersections

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.simultaneous_based_transport_factorizations
