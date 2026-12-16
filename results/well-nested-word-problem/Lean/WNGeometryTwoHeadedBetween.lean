import WNGeometryHeadedBetween

/-! Adding two leading quasiconvex factors gives the normal
form used by the four-subgroup product argument. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T→G}

private def fourGroup (H I A B : Subgroup G) : ℕ→Subgroup G
  | 0 => H
  | 1 => I
  | j+2 => alternatingGroup A B j

private def fourAllowed (H I A B A' B' : Subgroup G) (l : ℕ) : ℕ→Set G
  | 0 => H
  | 1 => I
  | j+2 => allowedBetween A B A' B' A B l j

theorem normalized_two_headed_between (m : Marking ev) (H I A B A' B' : Subgroup G)
    (a : A'≤A) (b : B'≤B) (aI : A⊓B≤A') (bI : A⊓B≤B') (K : ℕ)
    (firstTurn : JunctionBound m H I K) (secondTurn : JunctionBound m I A K)
    (turns : ∀ i, JunctionBound m (alternatingGroup A B i) (alternatingGroup A B (i+1)) K)
    {h i g : G} (hh : h∈H) (hi : i∈I)
    (spell : ∃ x∈A, ∃ y∈B, ∃ z : (A'⊔B' : Subgroup G), x*z.val*y=g) :
    ∃ (l : ℕ) (v : ℕ→G), orderedPrefix v (2*l+4)=h*(i*g) ∧ v 0∈H ∧ v 1∈I ∧
      (∀ j<2*l+2, v (j+2)∈allowedBetween A B A' B' A B l j) ∧
      Corners (wordDistance m) (orderedPrefix v) (fun _ => K) (2*l+4) := by
  obtain ⟨l,u,read,allowed⟩ := raw_allowed_between A B A' B' A B a b a b aI bI g spell
  let ambient := fourGroup H I A B
  let slots := fourAllowed H I A B A' B' l
  let n := 2*l+4
  let source := factorCons h (factorCons i u)
  have sourceRead : orderedPrefix source n=h*(i*g) := by
    change orderedPrefix (factorCons h (factorCons i u)) (((2*l+2)+1)+1)=h*(i*g)
    rw [ordered_prefix_cons,ordered_prefix_cons,read]
  have sourceAllowed (j : ℕ) (hj : j<n) : source j∈slots j := by
    cases j with
    | zero => exact hh
    | succ j =>
      cases j with
      | zero => exact hi
      | succ j => exact allowed j (by dsimp [n] at hj; omega)
  have inc (j : ℕ) (_ : j<n) : slots j⊆ambient j := by
    cases j with
    | zero => exact fun _ h => h
    | succ j =>
      cases j with
      | zero => exact fun _ h => h
      | succ j => exact allowed_between_inc le_rfl le_rfl a b l j
  have left (j : ℕ) (_ : j+1<n) (x : G) (hx : x∈slots (j+1)) (k : G)
      (hk : k∈ambient j⊓ambient (j+1)) : k*x∈slots (j+1) := by
    cases j with
    | zero => exact I.mul_mem hk.2 hx
    | succ j =>
      cases j with
      | zero =>
        have xA : x∈A := by simpa [slots,fourAllowed,allowedBetween] using hx
        have kA : k∈A := by simpa [ambient,fourGroup,alternatingGroup] using hk.2
        simpa [slots,fourAllowed,allowedBetween] using A.mul_mem kA xA
      | succ j =>
        have inter : k∈A⊓B := by
          change k∈alternatingGroup A B j⊓alternatingGroup A B (j+1) at hk
          rwa [alternatingGroup_inf_next] at hk
        exact (translated_between_factors a b aI bI l (j+1) hx inter).1
  have right (j : ℕ) (_ : j+1<n) (x : G) (hx : x∈slots j) (k : G)
      (hk : k∈ambient j⊓ambient (j+1)) : x*k∈slots j := by
    cases j with
    | zero => exact H.mul_mem hx hk.1
    | succ j =>
      cases j with
      | zero => exact I.mul_mem hx hk.1
      | succ j =>
        have inter : k∈A⊓B := by
          change k∈alternatingGroup A B j⊓alternatingGroup A B (j+1) at hk
          rwa [alternatingGroup_inf_next] at hk
        exact (translated_between_factors a b aI bI l j hx inter).2
  have turn (j : ℕ) (_ : j+2≤n) : JunctionBound m (ambient j) (ambient (j+1)) K := by
    cases j with
    | zero => exact firstTurn
    | succ j =>
      cases j with
      | zero => exact secondTurn
      | succ j => exact turns j
  obtain ⟨v,eq,shape,corners⟩ := normalized_product_corners m ambient slots n K source sourceAllowed inc left right turn
  exact ⟨l,v,eq.trans sourceRead,shape 0 (by dsimp [n]; omega),shape 1 (by dsimp [n]; omega),
    fun j hj => shape (j+2) (by dsimp [n]; omega),corners⟩

theorem two_headed_between_factors (A B A' B' : Subgroup G) (l : ℕ) (v : ℕ→G)
    (slots : ∀ j<2*l+2, v (j+2)∈allowedBetween A B A' B' A B l j) :
    ∃ z : (A'⊔B' : Subgroup G), v 2∈A ∧ v (2*l+3)∈B ∧
      v 0*(v 1*(v 2*z.val*v (2*l+3)))=orderedPrefix v (2*l+4) := by
  let w (j : ℕ) := v (j+1)
  have slots' (j : ℕ) (bound : j<2*l+2) : w (j+1)∈allowedBetween A B A' B' A B l j :=
    slots j bound
  obtain ⟨z,a,b,read⟩ := headed_between_factors A B A' B' l w slots'
  have split : v=factorCons (v 0) w := by
    funext j
    cases j <;> rfl
  have prefixEq : orderedPrefix v (2*l+4)=v 0*orderedPrefix w (2*l+3) :=
    (congrArg (fun f => orderedPrefix f (2*l+4)) split).trans (ordered_prefix_cons _ _ _)
  exact ⟨z,a,b,(congrArg (v 0*·) read).trans prefixEq.symm⟩

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.normalized_two_headed_between
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.two_headed_between_factors
