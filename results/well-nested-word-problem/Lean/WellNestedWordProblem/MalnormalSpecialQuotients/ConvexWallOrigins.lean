import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPhysicalHalfspaces

/-! A physical wall of a given colour has all its origins on one
side of any other wall of that colour. A convex carrier crossing
a wall contains a physical origin of that wall. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {L : Type} (E : L → L → Prop) (a : L) (q : Index E a)

private theorem side_avoids_colour (x : Artin E) (w : Word L) (avoid : ∀ d ∈ w, d.1 ≠ a) :
    physicalSide E a q (x*eval E w) = physicalSide E a q x := by
  induction w generalizing x with
  | nil => simp only [nil_eval,mul_one]
  | cons d w ih =>
    obtain ⟨b,s⟩ := d
    have no : ¬ crossesPhysical E a q b s x := fun hit => (avoid _ List.mem_cons_self) hit.1
    rw [cons_eval,←mul_assoc,ih _ (fun e h => avoid e (List.mem_cons_of_mem _ h)),
      physical_side_step E a q,ite_eq_right no]

theorem physical_side_constant_on_link_coset (ir : ¬E a a) {x y : Artin E}
    (same : (QuotientGroup.mk x : Index E a) = QuotientGroup.mk y) :
    physicalSide E a q x = physicalSide E a q y := by
  have read : x⁻¹*y ∈ linkGroup E a := QuotientGroup.eq.mp same
  obtain ⟨w,eq,minimal,_⟩ := geodesic_word E x y
  have inside : eval E w ∈ linkGroup E a := eq.symm ▸ read
  have avoid (d : L × Bool) (h : d ∈ w) : d.1 ≠ a := by
    intro wrong
    have adjacent := supported E (link E a) w minimal inside d h
    rw [wrong] at adjacent
    exact adjacent.elim ir ir
  have result := side_avoids_colour E a q x w avoid
  rw [eq,mul_inv_cancel_left] at result
  exact result.symm

private theorem prefix_between (x : Artin E) (p s : Word L) (short : Minimal E (p++s)) :
    dist E x (x*eval E p)+dist E (x*eval E p) (x*eval E (p++s)) = dist E x (x*eval E (p++s)) := by
  change size E (x⁻¹*(x*eval E p))+size E ((x*eval E p)⁻¹*(x*eval E (p++s))) =
    size E (x⁻¹*(x*eval E (p++s)))
  have cancel : (x*eval E p)⁻¹*(x*eval E (p++s)) = eval E s := by
    rw [app_eval,←mul_assoc x]
    exact inv_mul_cancel_left _ _
  have first : Minimal E p := minimal_subword E [] p s short
  have last : Minimal E s := by
    apply minimal_subword E p s []
    rwa [List.append_nil]
  rw [cancel,inv_mul_cancel_left,inv_mul_cancel_left,size_eq E p first,size_eq E s last,
    size_eq E _ short,List.length_append]

theorem physical_origin_in_convex_carrier {B : Set (Artin E)}
    (convex : GateBridge.Convex (wordMetric E) B) (ir : ¬E a a) {x y : Artin E}
    (hx : x ∈ B) (hy : y ∈ B) (opposite : physicalSide E a q x ≠ physicalSide E a q y) :
    ∃ h ∈ B, (QuotientGroup.mk h : Index E a) = q := by
  obtain ⟨w,read,minimal,_⟩ := geodesic_word E x y
  have last : x*eval E w = y := by rw [read,mul_inv_cancel_left]
  have apart : physicalSide E a q x ≠ physicalSide E a q (x*eval E w) := by rw [last]; exact opposite
  obtain ⟨u,t,v,split,eq⟩ := physical_separator_occurs_on_minimal E a q ir minimal apart
  refine ⟨origin E a (x*eval E u) t,?_,eq⟩
  have between (p s : Word L) (same : w = p++s) : x*eval E p ∈ B := by
    have close := prefix_between E x p s (same ▸ minimal)
    rw [←same,last] at close
    exact convex x hx y hy _ close
  cases t with
  | true => exact between u ((a,true)::v) split
  | false =>
    have at_ := between (u++[(a,false)]) v
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using split)
    change x*eval E u*(gen E a)⁻¹ ∈ B
    rwa [app_eval,cons_eval,nil_eval,mul_one,←mul_assoc] at at_

/-- If the origins of two same-colour walls are on different sides of a
third wall of the same colour, every convex carrier crossing both of
the first two walls also crosses the third. -/
theorem convex_carrier_cuts_intervening_wall (ir : ¬E a a)
    {B : Set (Artin E)} (convex : GateBridge.Convex (wordMetric E) B)
    {u v : Artin E} (between : physicalSide E a q u ≠ physicalSide E a q v)
    (left : ∃ x ∈ B, ∃ y ∈ B,
      physicalSide E a (QuotientGroup.mk u) x ≠ physicalSide E a (QuotientGroup.mk u) y)
    (right : ∃ x ∈ B, ∃ y ∈ B,
      physicalSide E a (QuotientGroup.mk v) x ≠ physicalSide E a (QuotientGroup.mk v) y) :
    ∃ x ∈ B, ∃ y ∈ B, physicalSide E a q x ≠ physicalSide E a q y := by
  obtain ⟨x,hx,y,hy,opposite⟩ := left
  obtain ⟨x',hx',y',hy',opposite'⟩ := right
  obtain ⟨r,hr,read⟩ := physical_origin_in_convex_carrier E a (QuotientGroup.mk u) convex ir hx hy opposite
  obtain ⟨s,hs,read'⟩ := physical_origin_in_convex_carrier E a (QuotientGroup.mk v) convex ir hx' hy' opposite'
  have left_side := physical_side_constant_on_link_coset E a q ir read
  have right_side := physical_side_constant_on_link_coset E a q ir read'
  exact ⟨r,hr,s,hs,fun impossible => between (left_side.symm.trans (impossible.trans right_side))⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.physical_origin_in_convex_carrier
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.convex_carrier_cuts_intervening_wall
