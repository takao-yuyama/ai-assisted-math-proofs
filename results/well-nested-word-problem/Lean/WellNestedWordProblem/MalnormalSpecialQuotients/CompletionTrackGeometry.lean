import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionCutPotentials
import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalRetraction
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopmentMetric

/-! The developed canonical retraction fixes the embedded
development, is equivariant, and has a uniform bound on its
movement along a single edge. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

def developedRetraction (g : Artin E) : Artin E := (travel X g (o,1)).2

theorem developed_retraction_in_original_sites (g : Artin E) :
    developedRetraction X o g∈sites X o := by
  obtain ⟨w,c,path,_,read⟩ := all_tracks X g o
  rw [developedRetraction,read,one_mul]
  exact ⟨w,path⟩

theorem developed_retraction_fixes_original_sites {g : Artin E} (h : g∈sites X o) :
    developedRetraction X o g=g := by
  obtain ⟨_,path⟩ := h
  rw [developedRetraction,original_travel X path,one_mul]

theorem developed_retraction_equivariant (h : pulledStabilizer X o) (g : Artin E) :
    developedRetraction X o (h.val*g)=(retraction X o h).val*developedRetraction X o g := by
  obtain ⟨w,c,_,_,read⟩ := all_tracks X g o
  rw [developedRetraction,travel_mul,(fixed_tracks X o h).2,one_mul,read,developedRetraction,read,one_mul]
  rfl

theorem developed_retraction_has_bounded_steps [Finite L] :
    ∃ M : ℕ, ∀ {x y : Artin E}, Step E x y → dist E (developedRetraction X o x) (developedRetraction X o y)≤M := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Fintype V := Fintype.ofFinite V
  let m (j : L×Bool×V) := Int.natAbs (signedDisplacement X j.1 j.2.1 j.2.2)
  let M := (Finset.univ : Finset (L×Bool×V)).sup m
  refine ⟨M,?_⟩
  rintro x _ ⟨⟨a,s⟩,rfl⟩
  let q := travel X x (o,1)
  change size E (q.2⁻¹*(travel X (x*letter E (a,s)) (o,1)).2)≤M
  rw [travel_mul,travel_signed]
  change size E (q.2⁻¹*(q.2*gen E a^(signedDisplacement X a s q.1)))≤M
  rw [inv_mul_cancel_left,artin_size_generator_zpow]
  exact Finset.le_sup (f:=m) (Finset.mem_univ (a,s,q.1))

/-- A source edge with its first endpoint outside the thickening cannot
join two distinct components of the complement of the target carrier. -/
theorem track_side_is_constant_outside_thickening {A : Type}
    (D T : Set (Artin E)) (M : ℕ)
    (bounded : ∀ {x y : Artin E}, Step E x y → dist E (developedRetraction X o x) (developedRetraction X o y)≤M)
    (thick : ∀ u∈sites X o, ∀ v∈D, dist E u v≤M → u∈T)
    (targetSide : Artin E→A)
    (constant : ∀ {x y : Artin E}, Step E x y → x∈sites X o → y∈sites X o →
      x∉D → y∉D → targetSide x=targetSide y)
    {x y : Artin E} (e : Step E x y) (outside : developedRetraction X o x∉T) :
    targetSide (developedRetraction X o x)=targetSide (developedRetraction X o y) := by
  let a := developedRetraction X o x
  let b := developedRetraction X o y
  have inA : a∈sites X o := developed_retraction_in_original_sites X o x
  have inB : b∈sites X o := developed_retraction_in_original_sites X o y
  have apath (u : Artin E) (occ : ArtinHull.interval E a u b) :
      u∈sites X o ∧ u∉D := by
    have sits := metric_convex X o inA inB occ
    refine ⟨sits,fun mem => outside (thick a inA u mem ?_)⟩
    have le : dist E a u≤dist E a b := by
      change dist E a u+dist E u b=dist E a b at occ
      omega
    exact le.trans (bounded e)
  have same (n : ℕ) (u : Artin E) (occ : ArtinHull.interval E a u b) (eq : dist E u b=n) :
      targetSide u=targetSide b := by
    induction n using Nat.strong_induction_on generalizing u with
    | h n ih =>
      by_cases done : u=b
      · rw [done]
      obtain ⟨v,edge,next⟩ := towards E u b done
      have one := step_one E edge
      have across : ArtinHull.interval E a v b := by
        change dist E a u+dist E u b=dist E a b at occ
        change dist E v b+1=dist E u b at next
        change dist E a v+dist E v b=dist E a b
        have high := (wordMetric E).triangle a u v
        have low := (wordMetric E).triangle a v b
        change dist E a v≤dist E a u+dist E u v at high
        change dist E a b≤dist E a v+dist E v b at low
        omega
      have delta : dist E v b<n := by
        change dist E v b+1=dist E u b at next
        omega
      exact (constant edge (apath u occ).1 (apath v across).1 (apath u occ).2 (apath v across).2).trans
        (ih _ delta v across rfl)
  have ini : ArtinHull.interval E a a b := by
    have zero : dist E a a=0 := (wordMetric E).refl _
    change dist E a a+dist E a b=dist E a b
    rw [zero,zero_add]
  exact same (dist E a b) a ini rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.developed_retraction_equivariant
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.developed_retraction_has_bounded_steps
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.track_side_is_constant_outside_thickening
