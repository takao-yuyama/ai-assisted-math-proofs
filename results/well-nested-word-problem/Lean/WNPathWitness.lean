import WNPathParameters
import WNPathGraph

/-! A path witness records a polynomial parameter family, the independent
parameter values that recover the path, and the finite choices permitted
at the identity. Binary graph concatenation preserves these properties. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations
variable {I G K : Type} [Group G]

def Witness (S R : Set (K→G)) (pool : Set (Block G)) (target : K→G) : Prop :=
  ∃ F : Family G K,(∀ h,F.value h∈Closure S) ∧ (∃h,F.value h=target) ∧
    F.value F.params.origin∈R ∧ F.variablePool⊆pool

theorem constant_witness (S : Set (K→G)) (x : K→G) (hx : x∈S) :
    Witness S {x} ∅ x := by
  refine ⟨Family.constant x,fun _ => WellNestedWordProblem.PathEquations.subset_closure S hx,
    ⟨(Bundle.empty G).origin,rfl⟩,rfl,?_⟩
  rintro _ ⟨i,rfl⟩
  exact Empty.elim i

theorem enlarge {S R R' : Set (K→G)} {P P' : Set (Block G)} {x} (h : Witness S R P x)
    (rr : R⊆R') (pp : P⊆P') : Witness S R' P' x := by
  obtain ⟨f,closed,actual,base,blocks⟩ := h
  exact ⟨f,closed,actual,rr base,blocks.trans pp⟩

private def pair (a b : Bundle G) : Bool→Bundle G
  | false => a
  | true => b

def binaryFamily (s t : Shape I) (a : Family G (Gaps s.slots)) (b : Family G (Gaps t.slots)) :
    Family G (Gaps (s*t).slots) where
  params := Bundle.merge (pair a.params b.params)
  value h := compose (·*·) (a.value (Bundle.part _ h false)) (b.value (Bundle.part _ h true))
  polynomial k := by
    let bs := pair a.params b.params
    let x (h : (Bundle.merge bs).Points) := a.value (Bundle.part bs h false)
    let y (h : (Bundle.merge bs).Points) := b.value (Bundle.part bs h true)
    let Z (j : Gaps s.slots⊕Gaps t.slots) (h : (Bundle.merge bs).Points) := Sum.elim (x h) (y h) j
    have inc (j) : Z j∈algebra (Bundle.merge bs).coord := by
      cases j with
      | inl k => exact Bundle.part_poly bs false (a.polynomial k)
      | inr k => exact Bundle.part_poly bs true (b.polynomial k)
    have out := eval_mem (Bundle.merge bs).coord inc (polys G s.slots t.slots k)
    change (fun h => (polys G s.slots t.slots k).eval (Sum.elim (x h) (y h)))∈_ at out
    simpa only [eval_polys] using out

theorem binary_witness (s t : Shape I)
    {S R : Set (Gaps s.slots→G)} {T U : Set (Gaps t.slots→G)} {V : Set (Gaps (s*t).slots→G)}
    {P Q : Set (Block G)} {x y}
    (paths : ∀a∈S,∀b∈T,compose (·*·) a b∈V) (ax : Witness S R P x) (byy : Witness T U Q y) :
    Witness V (Set.image2 (compose (·*·)) R U) (P∪Q) (compose (·*·) x y) := by
  obtain ⟨a,ha,⟨xa,recoverA⟩,ra,pa⟩ := ax
  obtain ⟨b,hb,⟨yb,recoverB⟩,rb,pb⟩ := byy
  let bs := pair a.params b.params
  let w := binaryFamily s t a b
  refine ⟨w,fun h => composition_closure s.slots t.slots paths (ha _) (hb _),?_,?_,?_⟩
  · let h : ∀i,(bs i).Points := fun | false => xa | true => yb
    refine ⟨Bundle.put bs h,?_⟩
    change compose (·*·) (a.value xa) (b.value yb)=_
    rw [recoverA,recoverB]
  · exact ⟨_,ra,_,rb,rfl⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    cases i with
    | false => exact Or.inl (pa ⟨j,rfl⟩)
    | true => exact Or.inr (pb ⟨j,rfl⟩)

#print axioms binary_witness
end WellNestedWordProblem.PathCoefficients.Families
