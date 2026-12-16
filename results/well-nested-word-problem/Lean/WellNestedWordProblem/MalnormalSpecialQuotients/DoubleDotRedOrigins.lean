import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedWallEdges

/-! The peripheral coset of a lifted red cube is determined by the
coordinate of its initial corner and by that corner in the red model. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))

omit [∀ i,Finite (Z i).W] in
private theorem inclusion_injective : Function.Injective (inclusion X o e) :=
  Subtype.val_injective.comp e.injective

include loops_at in
/-- The red origin determines its peripheral coset. -/
theorem red_origin_coset_unique (i : I) (R : RedCube (Z i)) (x : Artin E) (q r : G ⧸ P i)
    (left : AtPeripheralOrigin e P Z p (⟨i,q⟩ : Coset P) R x)
    (right : AtPeripheralOrigin e P Z p (⟨i,r⟩ : Coset P) R x) : q = r := by
  obtain ⟨v,v_at,v_read⟩ := left
  obtain ⟨w,w_at,w_read⟩ := right
  change inclusion X o e q.out * p.offset i * v.val = x at v_read
  change inclusion X o e r.out * p.offset i * w.val = x at w_read
  have paths : v.val*w.val⁻¹ ∈ loops (Z i).Y (p i) := by
    have h := reaches (Z i).Y (p i) v
    have k := reaches (Z i).Y (p i) w
    change proj (Z i).Y (p i) v = R.point ∅ at v_at
    change proj (Z i).Y (p i) w = R.point ∅ at w_at
    rw [v_at] at h
    rw [w_at] at k
    exact h.append k.reverse
  let φ := inclusion X o e
  let u := p.offset i
  have coord : φ (q.out⁻¹*r.out) = u*(v.val*w.val⁻¹)*u⁻¹ := by
    calc
      φ (q.out⁻¹*r.out) = (φ q.out)⁻¹*(φ r.out*u*w.val)*w.val⁻¹*u⁻¹ := by
        rw [map_mul,map_inv]
        group
      _ = u*(v.val*w.val⁻¹)*u⁻¹ := by
        rw [show φ r.out*u*w.val = x from w_read,←(show φ q.out*u*v.val = x from v_read)]
        group
  obtain ⟨k,hk,hread⟩ : u*(v.val*w.val⁻¹)*u⁻¹ ∈ (P i).map φ :=
    loops_at i ▸ p.based_of_loop i paths
  have hk' : q.out⁻¹*r.out ∈ P i := inclusion_injective e (hread.trans coord.symm) ▸ hk
  exact (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.mpr hk').trans (QuotientGroup.out_eq' r))


include loops_at in
/-- Every lifted red origin with a peripheral path has a coset,
obtained by closing the ambient path with that peripheral path. -/
theorem red_origin_coset_exists (i : I) (R : RedCube (Z i)) {x g : Artin E}
    (ambient : Path X o x ((Z i).vertex (R.point ∅)))
    (red : Path (Z i).Y (p i) g (R.point ∅)) :
    ∃ q : G ⧸ P i, AtPeripheralOrigin e P Z p (⟨i,q⟩ : Coset P) R x := by
  let u := p.offset i
  have red_base : Path X o (u*g) ((Z i).vertex (R.point ∅)) := (p.route i).append ((Z i).map_path red)
  let l : loops X o := ⟨x*(u*g)⁻¹,ambient.append red_base.reverse⟩
  let h : G := e.symm l
  let q : G ⧸ P i := QuotientGroup.mk h
  let φ := inclusion X o e
  have coord : φ h = x*(u*g)⁻¹ := by
    change (e (e.symm l)).val = _
    rw [e.apply_symm_apply]
  have repr : (QuotientGroup.mk q.out : G ⧸ P i) = QuotientGroup.mk h := QuotientGroup.out_eq' q
  have in_P : q.out⁻¹*h ∈ P i := QuotientGroup.eq.mp repr
  let k := u⁻¹ * φ (q.out⁻¹*h) * u
  have based : φ (q.out⁻¹*h) ∈ p.basedLoops i :=
    (loops_at i).symm ▸ Subgroup.mem_map_of_mem φ in_P
  have old : Path (Z i).Y (p i) k (p i) := p.loop_of_based i based
  let v : sites (Z i).Y (p i) := ⟨k*g,R.point ∅,old.append red⟩
  refine ⟨q,v,proj_of_path _ _ (old.append red),?_⟩
  change φ q.out * u * (k*g) = x
  calc
    φ q.out * u * (k*g) = (φ q.out * φ (q.out⁻¹*h))*(u*g) := by
      dsimp only [k]
      group
    _ = x := by rw [←map_mul,mul_inv_cancel_left,coord,inv_mul_cancel_right]

include loops_at in
theorem red_origin_coset (i : I) (R : RedCube (Z i)) {x g : Artin E}
    (ambient : Path X o x ((Z i).vertex (R.point ∅)))
    (red : Path (Z i).Y (p i) g (R.point ∅)) :
    ∃! q : G ⧸ P i, AtPeripheralOrigin e P Z p (⟨i,q⟩ : Coset P) R x := by
  obtain ⟨q,inside⟩ := red_origin_coset_exists e P Z p loops_at i R ambient red
  exact ⟨q,inside,fun r has => red_origin_coset_unique e P Z p loops_at i R x r q has inside⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_origin_coset
