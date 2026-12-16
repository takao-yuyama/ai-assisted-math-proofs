import WNGeometryDeepJoin

/-! Add one quasiconvex factor at the left of the alternating normal
form. Shortest-coset normalization also controls this new junction. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {G T : Type} [GroupLaw G] {ev : T → G}
attribute [local instance] Electric.Combing.toGroup

private def threeGroup (H A B : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | i+1 => alternatingGroup A B i

private def threeAllowed (H A B A' B' : Subgroup G) (l : ℕ) : ℕ → Set G
  | 0 => H
  | i+1 => allowedBetween A B A' B' A B l i

/-- Normalize a product with one additional leading factor, keeping
the specified outer factors and the deep intermediate syllables. -/
theorem normalized_headed_between (m : Marking ev) (H A B A' B' : Subgroup G)
    (a : A'≤A) (b : B'≤B) (aI : A⊓B≤A') (bI : A⊓B≤B') (K : ℕ)
    (firstTurn : JunctionBound m H A K)
    (turns : ∀ i, JunctionBound m (alternatingGroup A B i) (alternatingGroup A B (i+1)) K)
    {h g : G} (hh : h∈H)
    (spell : ∃ x∈A, ∃ y∈B, ∃ z : (A'⊔B' : Subgroup G), x*z.val*y=g) :
    ∃ (l : ℕ) (v : ℕ → G), orderedPrefix v (2*l+3)=h*g ∧ v 0∈H ∧
      (∀ i < 2*l+2, v (i+1)∈allowedBetween A B A' B' A B l i) ∧
      Corners (wordDistance m) (orderedPrefix v) (fun _ => K) (2*l+3) := by
  obtain ⟨l,f,read,allowed⟩ := raw_allowed_between A B A' B' A B a b a b aI bI g spell
  let ambient := threeGroup H A B
  let slots := threeAllowed H A B A' B' l
  let n := 2*l+3
  let source := factorCons h f
  have sourceRead : orderedPrefix source n = h*g := by
    change orderedPrefix (factorCons h f) ((2*l+2)+1)=h*g
    rw [ordered_prefix_cons,read]
  have sourceAllowed (i : ℕ) (hi : i<n) : source i∈slots i := by
    cases i with
    | zero => exact hh
    | succ j => exact allowed j (by dsimp [n] at hi; omega)
  have inc (i : ℕ) (_ : i<n) : slots i⊆ambient i := by
    cases i with
    | zero => exact fun _ h => h
    | succ j => exact allowed_between_inc le_rfl le_rfl a b l j
  have left (i : ℕ) (_ : i+1 < n) (x : G) (hx : x∈slots (i+1)) (k : G)
      (hk : k∈ambient i⊓ambient (i+1)) : k*x∈slots (i+1) := by
    cases i with
    | zero =>
      have xA : x∈A := by simpa [slots,threeAllowed,allowedBetween] using hx
      have kA : k∈A := by simpa [ambient,threeGroup,alternatingGroup] using hk.2
      simpa [slots,threeAllowed,allowedBetween] using A.mul_mem kA xA
    | succ j =>
      have inter : k∈A⊓B := by
        change k∈alternatingGroup A B j ⊓ alternatingGroup A B (j+1) at hk
        rwa [alternatingGroup_inf_next] at hk
      exact (translated_between_factors a b aI bI l (j+1) hx inter).1
  have right (i : ℕ) (_ : i+1 < n) (x : G) (hx : x∈slots i) (k : G)
      (hk : k∈ambient i⊓ambient (i+1)) : x*k∈slots i := by
    cases i with
    | zero => exact H.mul_mem hx hk.1
    | succ j =>
      have inter : k∈A⊓B := by
        change k∈alternatingGroup A B j ⊓ alternatingGroup A B (j+1) at hk
        rwa [alternatingGroup_inf_next] at hk
      exact (translated_between_factors a b aI bI l j hx inter).2
  have turn (i : ℕ) (_ : i+2≤n) : JunctionBound m (ambient i) (ambient (i+1)) K := by
    cases i with
    | zero => exact firstTurn
    | succ j => exact turns j
  obtain ⟨v,eq,shape,corners⟩ := normalized_product_corners m ambient slots n K source sourceAllowed inc left right turn
  exact ⟨l,v,eq.trans sourceRead,shape 0 (by dsimp [n]; omega),
     fun i hi => shape (i+1) (by dsimp [n]; omega),corners⟩

private theorem ordered_prefix_drop_one (f : ℕ → G) (n : ℕ) :
    orderedPrefix f (n+1)=f 0*orderedPrefix (fun i => f (i+1)) n := by
  have split : f=factorCons (f 0) (fun i => f (i+1)) := by funext i; cases i <;> rfl
  conv_lhs => rw [split]
  exact ordered_prefix_cons _ _ _

/-- Read the three outer factors and the subgroup containing the
interior product of a normalized headed word. -/
theorem headed_between_factors (A B A' B' : Subgroup G) (l : ℕ) (v : ℕ → G)
    (slots : ∀ i < 2*l+2, v (i+1)∈allowedBetween A B A' B' A B l i) :
    ∃ z : (A'⊔B' : Subgroup G), v 1∈A ∧ v (2*l+2)∈B ∧
      v 0*(v 1*z.val*v (2*l+2))=orderedPrefix v (2*l+3) := by
  let tail (i : ℕ) := v (i+2)
  let mid := orderedPrefix tail (2*l)
  have step (i : ℕ) (hi : i < 2*l) : tail i∈A'⊔B' := by
    have raw := slots (i+1) (by omega)
    have notLast : i≠2*l := by omega
    have allowed : tail i∈alternatingGroup A' B' (i+1) ∧ tail i∉alternatingGroup A B (i+1+1) := by
      simpa [tail,allowedBetween,notLast,Nat.add_assoc] using raw
    by_cases even : (i+1)%2=0
    · exact (le_sup_left : A'≤A'⊔B') (by simpa [alternatingGroup,even] using allowed.1)
    · exact (le_sup_right : B'≤A'⊔B') (by simpa [alternatingGroup,even] using allowed.1)
  have run (j : ℕ) (hj : j≤2*l) : orderedPrefix tail j∈A'⊔B' := by
    induction j with
    | zero => exact (A'⊔B' : Subgroup G).one_mem
    | succ j ih => exact (A'⊔B' : Subgroup G).mul_mem (ih (by omega)) (step j (by omega))
  refine ⟨⟨mid,run (2*l) le_rfl⟩,?_,?_,?_⟩
  · simpa [allowedBetween] using slots 0 (by omega)
  · simpa [allowedBetween,show 2*l+1≠0 by omega] using slots (2*l+1) (by omega)
  · change v 0*(v 1*mid*v (2*l+2))=orderedPrefix v ((2*l+2)+1)
    rw [ordered_prefix_drop_one]
    have readTail : orderedPrefix (fun i => v (i+1)) (2*l+2) =
        v 1*orderedPrefix tail (2*l+1) := by
      exact ordered_prefix_drop_one (fun i => v (i+1)) (2*l+1)
    rw [readTail,orderedPrefix]
    change v 0*(v 1*mid*v (2*l+2))=v 0*(v 1*(mid*v (2*l+2)))
    rw [mul_assoc (v 1)]

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.normalized_headed_between
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.headed_between_factors
