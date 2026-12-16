import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinChamberSheets
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinColorReadings
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConvexLocal

/-! The physical positive-side carrier at a cut hyperplane is
described by a link coset. Intersecting this coset with one
black chamber retains metric convexity in the actual development. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
noncomputable section

variable {L V : Type} {E : L → L → Prop}

theorem link_coset_convex (a : L) (c : Index E a) :
    ArtinHull.Convex {g : Artin E | (QuotientGroup.mk g : Index E a) = c} := by
  classical
  intro x hx z hz y between
  have around : (QuotientGroup.mk x : Index E a) = QuotientGroup.mk z := hx.trans hz.symm
  obtain ⟨p,ep,_,lp⟩ := geodesic_word E x y
  obtain ⟨q,eq,_,lq⟩ := geodesic_word E y z
  have read : eval E (p++q) = x⁻¹*z := by
    rw [app_eval,ep,eq,mul_assoc,mul_inv_cancel_left]
  have shortest : Minimal E (p++q) :=
    optimal_of_length E _ (by rw [read,List.length_append,lp,lq]; exact between)
  have member : eval E (p++q) ∈ linkGroup E a := read.symm ▸ QuotientGroup.eq.mp around
  have keep := supported E (ArtinWords.link E a) (p++q) shortest member
  have selected : select (ArtinWords.link E a) p = p := by
    apply List.filter_eq_self.mpr
    intro d hd
    exact decide_eq_true (keep d (List.mem_append_left q hd))
  have evaluate := select_eval E (ArtinWords.link E a) p
  rw [selected,ep] at evaluate
  have belongs : x⁻¹*y ∈ linkGroup E a := by
    rw [evaluate]
    simpa only [ep,linkGroup] using Artin.filter_mem (ArtinWords.link E a) (eval E p)
  exact (QuotientGroup.eq.mpr belongs).symm.trans hx

variable [Finite V] (X : Local E V) (o : V)

/-- The part of a physical wall origin coset in an actual black
cut component, with its inherited developed metric. -/
def wallChamber (C : Set (Hyperplane X)) (k : Component X o C) (a : L) (c : Index E a) :
    Set (sites X o) :=
  {v | v ∈ block X o C k ∧ (QuotientGroup.mk v.val : Index E a) = c}

theorem wall_chamber_convex (C : Set (Hyperplane X)) (k : Component X o C) (a : L) (c : Index E a)
    (p : Arc (metric X o)) (left : p.first ∈ wallChamber X o C k a c)
    (right : p.last ∈ wallChamber X o C k a c) (i : ℕ) (hi : i ≤ p.n) :
    p.v i ∈ wallChamber X o C k a c := by
  have bt : ArtinHull.interval E p.first.val (p.v i).val p.last.val := by
    change (metric X o).d p.first (p.v i) + (metric X o).d (p.v i) p.last =
      (metric X o).d p.first p.last
    rw [p.from_first i hi,p.to_last i hi,p.endpoints]
    omega
  exact ⟨block_convex X o C k left.1 right.1 _ bt,
    link_coset_convex a c _ left.2 _ right.2 _ bt⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal.wall_chamber_convex
