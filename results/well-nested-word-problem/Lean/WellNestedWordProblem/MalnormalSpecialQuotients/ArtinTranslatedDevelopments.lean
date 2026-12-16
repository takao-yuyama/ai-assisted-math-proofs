import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralChamberCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexHull

/-! Changing the foot of a developed peripheral model translates
its actual Artin coordinates. Superconvexity is preserved by that
translation and by the normal and parity covers. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}

/-- The Artin coordinates of a developed vertex transform by left
translation along any specified path between the two feet. -/
def translateSites {o p : V} {g : Artin E} (path : Path X o g p) :
    sites X p ≃ sites X o where
  toFun v := ⟨g*v.val,by
    obtain ⟨z,h⟩ := v.property
    exact ⟨z,path.append h⟩⟩
  invFun v := ⟨g⁻¹*v.val,by
    obtain ⟨z,h⟩ := v.property
    exact ⟨z,path.reverse.append h⟩⟩
  left_inv v := Subtype.ext (inv_mul_cancel_left g v.val)
  right_inv v := Subtype.ext (mul_inv_cancel_left g v.val)

theorem translateSites_dist {o p : V} {g : Artin E} (path : Path X o g p) (x y : sites X p) :
    (metric X o).d (translateSites path x) (translateSites path y) = (metric X p).d x y :=
  by
    change ArtinWords.size E ((g*x.val)⁻¹*(g*y.val)) = ArtinWords.size E (x.val⁻¹*y.val)
    congr 1
    group

theorem translated_sites {o p : V} {g : Artin E} (path : Path X o g p) :
    (g*·) '' (sites X p) = sites X o := by
  ext a
  constructor
  · rintro ⟨b,mem,rfl⟩
    exact (translateSites path ⟨b,mem⟩).property
  · intro mem
    let e := translateSites path
    let z := e.symm ⟨a,mem⟩
    exact ⟨z.val,z.property,congrArg Subtype.val (e.apply_symm_apply ⟨a,mem⟩)⟩

/-- A translated superconvex red carrier is superconvex in the
development at the new basepoint, in its original Artin metric. -/
theorem contains_lines_translated {o p : V} {g : Artin E} (path : Path X o g p)
    (Y : Set (Artin E)) (line : ContainsLines (metric X p) {v | v.val ∈ Y}) :
    ContainsLines (metric X o) {v | v.val ∈ (g*·) '' Y} := by
  let e := translateSites path
  have distance (x y : sites X o) :
      (metric X p).d (e.symm x) (e.symm y) = (metric X o).d x y := by
    rw [←translateSites_dist path]
    change (metric X o).d (e (e.symm x)) (e (e.symm y)) = _
    rw [e.apply_symm_apply,e.apply_symm_apply]
  rintro a ⟨R,near⟩ i
  let b : Line (metric X p) := {
    atIndex := fun k => e.symm (a.atIndex k)
    isometric := fun m n h => (distance _ _).trans (a.isometric m n h) }
  have inside (k : ℤ) : b.atIndex k ∈ WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex.neighborhood (metric X p) {v | v.val ∈ Y} R := by
    obtain ⟨v,⟨y,hy,hv⟩,bound⟩ := near k
    refine ⟨e.symm v,?_,(distance _ _).le.trans bound⟩
    change g⁻¹*v.val ∈ Y
    simpa only [←hv,inv_mul_cancel_left] using hy
  exact ⟨(b.atIndex i).val,line b ⟨R,inside⟩ i,
    congrArg Subtype.val (e.apply_symm_apply (a.atIndex i))⟩

theorem double_dot_sites (o : V) (s : Mask X) : sites (cover X) (o,s) = sites X o := by
  ext g
  constructor
  · rintro ⟨v,p⟩
    exact ⟨v.1,forget X p⟩
  · rintro ⟨v,p⟩
    obtain ⟨t,lifted⟩ := lift X p s
    exact ⟨(v,t),lifted⟩

theorem peripheral_elevation_sites (Z : Peripheral X) (p : Z.W) (s : Mask X) :
    sites (DoubleDot.Peripheral.elevation Z) (p,s) = sites Z.Y p := by
  ext g
  constructor
  · rintro ⟨v,path⟩
    exact ⟨v.1,DoubleDot.Peripheral.downstairs Z path⟩
  · rintro ⟨v,path⟩
    obtain ⟨t,lifted⟩ := DoubleDot.Peripheral.lift_path Z path s
    exact ⟨(v,t),lifted⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.contains_lines_translated
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.peripheral_elevation_sites
