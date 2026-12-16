import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFiniteCoverWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopment
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCarriers

/-! A wall identification in an actual finite cover lifts to a
link path. Two physical walls identified downstairs therefore lie
in the same orbit of the finite-cover deck subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
variable {L V Q : Type} [Finite V] [Group Q] {E : L → L → Prop}
variable (X : Local E V) (o : V) (q : Artin E →* Q)

/-- A common wall of the finite covering local model identifies two
physical hyperplanes by an element of the kernel in the deck group. -/
theorem same_finite_wall_has_deck_translate (a : L) (u v : sites X o)
    {u' v' : V}
    (eu : X.edge a (proj X o u) u') (ev : X.edge a (proj X o v) v')
    (eq : wall (finiteCover X q) a
      (lift_edge X q a (q u.val) (q (u.val*gen E a)) eu (map_mul q ..)) =
      wall (finiteCover X q) a
      (lift_edge X q a (q v.val) (q (v.val*gen E a)) ev (map_mul q ..))) :
    ∃ k : loops X o, q k.val=1 ∧
      (QuotientGroup.mk (k.val*u.val) : Index E a) = QuotientGroup.mk v.val := by
  obtain ⟨g,path⟩ := (same_wall (finiteCover X q) a _ _).mp eq
  let h := LabelRestriction.inclusion E (DoubleDot.link E a) g
  have inside : h∈linkGroup E a := by
    change h∈Artin.inducedSubgroup E (DoubleDot.link E a)
    rw [←LabelRestriction.range_eq]
    exact ⟨g,rfl⟩
  have lifted := LabelRestriction.extend_path (DoubleDot.link E a) (finiteCover X q) path
  obtain ⟨lower,read⟩ := transfer X q lifted
  change Path X (proj X o u) h (proj X o v) at lower
  change q v.val=q u.val*q h at read
  let k : loops X o :=
    ⟨v.val*(u.val*h)⁻¹,(reaches X o v).append ((reaches X o u).append lower).reverse⟩
  refine ⟨k,?_,QuotientGroup.eq.mpr ?_⟩
  · change q (v.val*(u.val*h)⁻¹)=1
    rw [map_mul,map_inv,map_mul,←read,mul_inv_cancel]
  · have cancel : (k.val*u.val)⁻¹*v.val=h := by dsimp [k]; group
    rwa [cancel]

end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.same_finite_wall_has_deck_translate
