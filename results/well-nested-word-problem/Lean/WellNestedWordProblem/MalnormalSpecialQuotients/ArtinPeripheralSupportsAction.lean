import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralOverlap
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTranslatedDevelopments

/-! A developed peripheral component is a convex, superconvex
carrier. The deck action moves the carrier together with its
actual peripheral coset. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {G L V I : Type} [Group G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} (X : Local E V) (o : V) (e : G ≃* loops X o)
variable (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)

omit [Fintype L] [Finite V] [Fintype I] in
theorem peripheral_support_translated (c : Coset P) :
    peripheralSupport X o e P Z p c =
      {v | v.val ∈ (peripheralStart X o e p c * ·) '' sites (Z c.label).Y (p c.label)} := by
  ext v
  constructor
  · rintro ⟨y,read⟩
    exact ⟨y.val,y.property,read⟩
  · rintro ⟨y,within,read⟩
    exact ⟨⟨y,within⟩,read⟩

omit [Fintype L] [Finite V] [Fintype I] in
theorem peripheral_support_nonempty (c : Coset P) : (peripheralSupport X o e P Z p c).Nonempty := by
  let path := peripheral_start_route X o e p c
  refine ⟨⟨_,_,path⟩,⟨1,p c.label,.nil _⟩,?_⟩
  exact mul_one _

omit [Finite V] [Fintype I] in
theorem peripheral_support_convex (c : Coset P) (a : Arc (metric X o))
    (hs : a.first ∈ peripheralSupport X o e P Z p c) (ht : a.last ∈ peripheralSupport X o e P Z p c)
    (i : ℕ) (hi : i ≤ a.n) : a.v i ∈ peripheralSupport X o e P Z p c := by
  obtain ⟨x,eq₁⟩ := hs
  obtain ⟨y,eq₂⟩ := ht
  let g := peripheralStart X o e p c
  let z := g⁻¹*(a.v i).val
  have first : g⁻¹*a.first.val = x.val := by rw [←eq₁,inv_mul_cancel_left]
  have last : g⁻¹*a.last.val = y.val := by rw [←eq₂,inv_mul_cancel_left]
  have bt : dist E x.val z + dist E z y.val = dist E x.val y.val := by
    rw [←first,←last,show z = g⁻¹*(a.v i).val from rfl,translate_dist,translate_dist,translate_dist]
    change (metric X o).d a.first (a.v i) + (metric X o).d (a.v i) a.last = (metric X o).d a.first a.last
    rw [a.from_first i hi,a.to_last i hi,a.endpoints]
    omega
  refine ⟨⟨z,metric_convex (Z c.label).Y (p c.label) x.property y.property bt⟩,?_⟩
  exact mul_inv_cancel_left g (a.v i).val

omit [Fintype L] [Finite V] [Fintype I] in
theorem peripheral_support_superconvex (c : Coset P)
    (super_ : ∀ i,ContainsLines (metric X o) (p.support i)) :
    ContainsLines (metric X o) (peripheralSupport X o e P Z p c) := by
  have eq : peripheralSupport X o e P Z p c =
      {v | v.val ∈ (inclusion X o e c.coset.out * ·) '' (Subtype.val '' p.support c.label)} := by
    ext v
    constructor
    · rintro ⟨y,read⟩
      obtain ⟨_,loc⟩ := y.property
      let w : sites X o := ⟨_,_,(p.route c.label).append ((Z c.label).map_path loc)⟩
      exact ⟨w.val,⟨w,⟨y,rfl⟩,rfl⟩,by simpa only [peripheralStart,mul_assoc] using read⟩
    · rintro ⟨_,⟨w,⟨y,eq⟩,rfl⟩,read⟩
      exact ⟨y,by simpa only [peripheralStart,mul_assoc,eq] using read⟩
  rw [eq]
  refine contains_lines_translated (e c.coset.out).property _ ?_
  have same : {v : sites X o | v.val ∈ Subtype.val '' p.support c.label} = p.support c.label := by
    ext v
    exact ⟨fun ⟨w,h,eq⟩ => (Subtype.ext eq : w = v) ▸ h, fun h => ⟨v,h,rfl⟩⟩
  rw [same]
  exact super_ c.label

omit [Fintype L] [Finite V] [Fintype I] in
/-- Left translation carries the physical support to that of the
translated peripheral coset, even though their chosen representatives
can differ by a peripheral element. -/
theorem move_peripheral_support
    (based : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (g : G) (c : Coset P) {x y : sites X o}
    (read : inclusion X o e g * x.val = y.val)
    (hit : x ∈ peripheralSupport X o e P Z p c) :
    y ∈ peripheralSupport X o e P Z p (g • c) := by
  obtain ⟨k,moved⟩ := left_translate_peripheral_start X o e p based g c
  obtain ⟨z,eq⟩ := hit
  obtain ⟨_,loc⟩ := z.property
  let u : sites (Z c.label).Y (p c.label) := ⟨_,_,k.property.append loc⟩
  refine ⟨u,?_⟩
  change peripheralStart X o e p (g • c) * (k.val*z.val) = y.val
  rw [←mul_assoc,moved,mul_assoc,eq,read]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.peripheral_support_superconvex
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.move_peripheral_support
