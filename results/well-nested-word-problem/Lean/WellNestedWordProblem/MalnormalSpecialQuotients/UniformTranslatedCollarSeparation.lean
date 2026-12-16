import WellNestedWordProblem.MalnormalSpecialQuotients.UniformCarrierWallSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.CollarPointOrbits

/-! Uniform separation on a finite list of base collars extends
to every translated collar. The cooriented wall reads are counted
using the bijection of the retained wall families. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.Geometry
noncomputable section
variable {G V I J : Type} [Group G] [MulAction G V] [MulAction G I] [Finite J]
variable {K : I→Type} {M : Distance V}

theorem uniform_wall_separation_over_collar_translates
    (C : I→Set V) (base : J→I) (cover : ∀ i,∃ (j : J) (g : G),g • base j=i)
    (move : ∀ (g : G) i x,g • x∈C (g • i) ↔ x∈C i)
    (iso : ∀ (g : G) x y,M.d (g • x) (g • y)=M.d x y)
    (walls : ∀ (g : G) i,K i≃K (g • i))
    (side : ∀ i,K i→V→Bool)
    (natural : ∀ (g : G) i k x,side (g • i) (walls g i k) (g • x)=side i k x)
    (atBase : ∀ j B,∃ R,∀ x∈C (base j),∀ y∈C (base j),R<M.d x y →
      B<(physicalSeparators (side (base j)) x y).ncard) :
    ∀ B,∃ R,∀ i,∀ x∈C i,∀ y∈C i,R<M.d x y → B<(physicalSeparators (side i) x y).ncard := by
  classical
  let _ := Fintype.ofFinite J
  intro B
  choose r detects using fun j=>atBase j B
  refine ⟨Finset.univ.sup r,?_⟩
  intro i x hx y hy far
  obtain ⟨j,g,rfl⟩ := cover i
  obtain ⟨u,rfl⟩ := (MulAction.toPerm g).surjective x
  obtain ⟨v,rfl⟩ := (MulAction.toPerm g).surjective y
  change g • u∈C (g • base j) at hx
  change g • v∈C (g • base j) at hy
  change Finset.univ.sup r<M.d (g • u) (g • v) at far
  rw [iso] at far
  have count : (physicalSeparators (side (g • base j)) (g • u) (g • v)).ncard=
      (physicalSeparators (side (base j)) u v).ncard := by
    let e := walls g (base j)
    have eq : e '' physicalSeparators (side (base j)) u v=
        physicalSeparators (side (g • base j)) (g • u) (g • v) := by
      ext w
      obtain ⟨k,rfl⟩ := e.surjective w
      have imageRead : e k∈e '' physicalSeparators (side (base j)) u v ↔
          k∈physicalSeparators (side (base j)) u v := by
        constructor
        · rintro ⟨t,ht,hit⟩
          exact e.injective hit ▸ ht
        · exact fun h=>⟨k,h,rfl⟩
      rw [imageRead]
      change (side (base j) k u≠side (base j) k v) ↔
        (side (g • base j) (walls g (base j) k) (g • u)≠side (g • base j) (walls g (base j) k) (g • v))
      rw [natural,natural]
    rw [←eq,Set.ncard_image_of_injective _ e.injective]
  change B<(physicalSeparators (side (g • base j)) (g • u) (g • v)).ncard
  rw [count]
  exact detects j u ((move g _ _).mp hx) v ((move g _ _).mp hy)
    ((Finset.le_sup (f:=r) (Finset.mem_univ j)).trans_lt far)

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.uniform_wall_separation_over_collar_translates
