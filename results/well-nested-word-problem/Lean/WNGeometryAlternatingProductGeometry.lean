import WNGeometryNormalizedProductCorners

/-! Geometry of alternating products of two refined subgroups.
The outer factors may lie in the larger subgroups. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {G T : Type} [GroupLaw G] {ev : T → G}
attribute [local instance] Electric.Combing.toGroup

def alternatingGroup (A B : Subgroup G) (i : ℕ) : Subgroup G :=
  if i%2=0 then A else B

theorem alternatingGroup_inf_next (A B : Subgroup G) (i : ℕ) :
    alternatingGroup A B i ⊓ alternatingGroup A B (i+1)=A⊓B := by
  by_cases even : i%2=0
  · have odd : (i+1)%2≠0 := by omega
    simp [alternatingGroup,even,odd]
  · have odd : (i+1)%2=0 := by omega
    simp [alternatingGroup,even,odd,inf_comm]

theorem alternating_junction_bound (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (A B : Subgroup G) {P Q : ℕ} (qA : IsQuasiconvex m A P) (qB : IsQuasiconvex m B Q) :
    ∃ K, ∀ i, JunctionBound m (alternatingGroup A B i) (alternatingGroup A B (i+1)) K := by
  obtain ⟨AtoB,ab⟩ := bounded_cancellation_of_nearest_intersection m C hyp A B qA qB
  obtain ⟨BtoA,ba⟩ := bounded_cancellation_of_nearest_intersection m C hyp B A qB qA
  refine ⟨max AtoB BtoA,?_⟩
  intro i
  by_cases even : i%2=0
  · have odd : (i+1)%2≠0 := by omega
    simpa [alternatingGroup,even,odd] using
      (JunctionBound.mono (m := m) (H := A) (J := B) ab (Nat.le_max_left ..))
  · have odd : (i+1)%2=0 := by omega
    simpa [alternatingGroup,even,odd] using
      (JunctionBound.mono (m := m) (H := B) (J := A) ba (Nat.le_max_right ..))

def allowedBetween (A B A' B' U V : Subgroup G) (l i : ℕ) : Set G :=
  if i=0 then U else if i=2*l+1 then V else
    (alternatingGroup A' B' i : Set G) \ (alternatingGroup A B (i+1) : Set G)

theorem allowed_between_inc {A B A' B' U V : Subgroup G}
    (u : U≤A) (v : V≤B) (a : A'≤A) (b : B'≤B) (l i : ℕ) :
    allowedBetween A B A' B' U V l i ⊆ alternatingGroup A B i := by
  classical
  intro x hx
  by_cases first : i=0
  · subst i
    exact u (by simpa [allowedBetween] using hx)
  by_cases last : i=2*l+1
  · have odd : i%2≠0 := by omega
    have inV : x∈V := by simpa [allowedBetween,first,last] using hx
    simpa [alternatingGroup,odd] using v inV
  by_cases even : i%2=0
  · have inA : x∈A' := ((by simpa [allowedBetween,first,last,alternatingGroup,even] using hx :
        x∈A' ∧ x∉alternatingGroup A B (i+1))).1
    simpa [alternatingGroup,even] using a inA
  · have inB : x∈B' := ((by simpa [allowedBetween,first,last,alternatingGroup,even] using hx :
        x∈B' ∧ x∉alternatingGroup A B (i+1))).1
    simpa [alternatingGroup,even] using b inB

theorem translated_between_factors {A B A' B' U V : Subgroup G}
    (aU : A'≤U) (bV : B'≤V) (aI : A⊓B≤A') (bI : A⊓B≤B') (l i : ℕ)
    {x k : G} (hx : x∈allowedBetween A B A' B' U V l i) (hk : k∈A⊓B) :
    k*x∈allowedBetween A B A' B' U V l i ∧ x*k∈allowedBetween A B A' B' U V l i := by
  by_cases first : i=0
  · have inU : x∈U := by simpa [allowedBetween,first] using hx
    have kU := aU (aI hk)
    simpa [allowedBetween,first] using And.intro (U.mul_mem kU inU) (U.mul_mem inU kU)
  by_cases last : i=2*l+1
  · have inV : x∈V := by simpa [allowedBetween,first,last] using hx
    have kV := bV (bI hk)
    simpa [allowedBetween,first,last] using And.intro (V.mul_mem kV inV) (V.mul_mem inV kV)
  have inc : alternatingGroup A B i ⊓ alternatingGroup A B (i+1) ≤ alternatingGroup A' B' i := by
    rw [alternatingGroup_inf_next]
    by_cases even : i%2=0
    · simpa [alternatingGroup,even] using aI
    · simpa [alternatingGroup,even] using bI
  have both : k∈alternatingGroup A B i ⊓ alternatingGroup A B (i+1) := by
    rwa [alternatingGroup_inf_next]
  have into : x∈alternatingGroup A' B' i ∧ x∉alternatingGroup A B (i+1) := by
    simpa [allowedBetween,first,last] using hx
  simpa [allowedBetween,first,last] using refined_factor_move inc into both

/-- Find an alternating spelling with prescribed outer groups. -/
theorem raw_allowed_between (A B A' B' U V : Subgroup G)
    (a : A'≤A) (b : B'≤B) (aU : A'≤U) (bV : B'≤V) (aI : A⊓B≤A') (bI : A⊓B≤B')
    (g : G) (spell : ∃ x∈U, ∃ y∈V, ∃ z : (A'⊔B' : Subgroup G), x*z.val*y=g) :
    ∃ (l : ℕ) (f : ℕ → G), orderedPrefix f (2*l+2)=g ∧
      ∀ i < 2*l+2, f i∈allowedBetween A B A' B' U V l i := by
  obtain ⟨l,f,read,left,right,mid⟩ := between_factors A' B' U V aU bV spell
  refine ⟨l,f,read,?_⟩
  intro i hi
  by_cases first : i=0
  · subst i
    simpa [allowedBetween] using left
  by_cases last : i=2*l+1
  · simpa [allowedBetween,first,last] using last ▸ right
  have core := mid i (by omega) (by omega)
  by_cases even : i%2=0
  · have odd : (i+1)%2≠0 := by omega
    have info : f i∈A' ∧ f i∉B' := by simpa [even] using core
    have avoid : f i∉B := fun h => info.2 (bI ⟨a info.1,h⟩)
    simpa [allowedBetween,first,last,alternatingGroup,even,odd] using And.intro info.1 avoid
  · have odd : (i+1)%2=0 := by omega
    have info : f i∈B' ∧ f i∉A' := by simpa [even] using core
    have avoid : f i∉A := fun h => info.2 (aI ⟨h,b info.1⟩)
    simpa [allowedBetween,first,last,alternatingGroup,even,odd] using And.intro info.1 avoid

theorem normalized_between (m : Marking ev) (A B A' B' U V : Subgroup G)
    (u : U≤A) (v : V≤B) (aU : A'≤U) (bV : B'≤V) (aI : A⊓B≤A') (bI : A⊓B≤B')
    (K : ℕ) (turns : ∀ i, JunctionBound m (alternatingGroup A B i) (alternatingGroup A B (i+1)) K)
    (g : G) (spell : ∃ x∈U, ∃ y∈V, ∃ z : (A'⊔B' : Subgroup G), x*z.val*y=g) :
    ∃ (l : ℕ) (f : ℕ → G), orderedPrefix f (2*l+2)=g ∧
      (∀ i < 2*l+2, f i∈allowedBetween A B A' B' U V l i) ∧
      Corners (wordDistance m) (orderedPrefix f) (fun _ => K) (2*l+2) := by
  obtain ⟨l,f,read,allowed⟩ := raw_allowed_between A B A' B' U V
    (aU.trans u) (bV.trans v) aU bV aI bI g spell
  let domain := alternatingGroup A B
  let slots := allowedBetween A B A' B' U V l
  obtain ⟨g',eq,inside,corners⟩ := normalized_product_corners m domain slots (2*l+2) K f allowed
    (fun i _ => allowed_between_inc u v (aU.trans u) (bV.trans v) l i)
    (fun i _ _ h _ k => (translated_between_factors aU bV aI bI l (i+1) h
      ((alternatingGroup_inf_next A B i) ▸ k)).1)
    (fun i _ _ h _ k => (translated_between_factors aU bV aI bI l i h
      ((alternatingGroup_inf_next A B i) ▸ k)).2)
    (fun i _ => turns i)
  exact ⟨l,g',eq.trans read,inside,corners⟩

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.alternating_junction_bound
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.normalized_between
