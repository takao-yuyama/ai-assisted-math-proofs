import WNGeometryAlternatingProductGeometry
import WNGeometryLongInteriorTracking

/-! Deep refinements of two quasiconvex subgroups generate a
quasiconvex subgroup and do not create short elements in the
product with the two original factors. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {G T : Type} [GroupLaw G] {ev : T → G}
attribute [local instance] Electric.Combing.toGroup

def DeepOutsideIntersection (m : Marking ev) (A B A' B' : Subgroup G) (R : ℕ) : Prop :=
  ∀ x, (x∈A' ∨ x∈B') → x∉A⊓B → R < (wordDistance m).d 1 x

private theorem between_step_long (m : Marking ev) (A B A' B' U V : Subgroup G) (R l : ℕ)
    (deep : DeepOutsideIntersection m A B A' B' R) (f : ℕ → G)
    (allow : ∀ i < 2*l+2, f i∈allowedBetween A B A' B' U V l i) (i : ℕ) (hi : 0 < i)
    (before : i+1 < 2*l+2) : R < (wordDistance m).d (orderedPrefix f i) (orderedPrefix f (i+1)) := by
  let D := wordDistance m
  have source := allow i (by omega)
  have nonzero : i≠0 := by omega
  have last : i≠2*l+1 := by omega
  have inside : f i∈alternatingGroup A' B' i ∧ f i∉alternatingGroup A B (i+1) := by
    simpa [allowedBetween,nonzero,last] using source
  have inUnion : f i∈A' ∨ f i∈B' := by
    by_cases even : i%2=0
    · exact .inl (by simpa [alternatingGroup,even] using inside.1)
    · exact .inr (by simpa [alternatingGroup,even] using inside.1)
  have miss : f i∉A⊓B := by
    intro hx
    apply inside.2
    by_cases even : (i+1)%2=0
    · simpa [alternatingGroup,even] using hx.1
    · simpa [alternatingGroup,even] using hx.2
  have eq := MullerSchupp.CenterGeometry.dist_translate m.norm (orderedPrefix f i) 1 (f i)
  change D.d (orderedPrefix f i*1) (orderedPrefix f (i+1))=D.d 1 (f i) at eq
  rw [mul_one] at eq
  rw [eq]
  exact deep _ inUnion miss

/-- Minasyan's short-product estimate for two refined subgroups.
Its proof requires no finiteness assumption on their intersection. -/
theorem no_short_new_between_products (m : Marking ev) (C K R : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (A B A' B' : Subgroup G) (a : A'≤A) (b : B'≤B) (aI : A⊓B≤A') (bI : A⊓B≤B')
    (turns : ∀ i, JunctionBound m (alternatingGroup A B i) (alternatingGroup A B (i+1)) K)
    (deep : DeepOutsideIntersection m A B A' B' (R+3*K+5*C))
    (g : G) (short : (wordDistance m).d 1 g ≤ R)
    (spell : ∃ x∈A, ∃ y∈B, ∃ z : (A'⊔B' : Subgroup G), x*z.val*y=g) :
    ∃ x∈A, ∃ y∈B, x*y=g := by
  obtain ⟨l,f,read,allow,corners⟩ := normalized_between m A B A' B' A B le_rfl le_rfl a b aI bI K turns g spell
  have noMiddle : l=0 := by
    by_contra! positive
    have wide (i) (prev : 0 < i) (next : i+1 < 2*l+2) :
        K+2*C < (wordDistance m).d (orderedPrefix f i) (orderedPrefix f (i+1)) :=
      lt_of_le_of_lt (by omega) (between_step_long m A B A' B' A B _ l deep f allow i prev next)
    have e := interior_link_length_le C K hyp (orderedPrefix f) (2*l+2) corners wide 1 (by omega) (by omega)
    have big := between_step_long m A B A' B' A B _ l deep f allow 1 (by omega) (by omega)
    rw [read] at e
    change _ ≤ (wordDistance m).d 1 g+3*K+5*C at e
    omega
  subst l
  refine ⟨f 0,?_,f 1,?_,?_⟩
  · simpa [allowedBetween] using allow 0 (by omega)
  · simpa [allowedBetween] using allow 1 (by omega)
  · simpa [orderedPrefix] using read

private theorem allowed_refined_mem_join (A B A' B' : Subgroup G) (l i : ℕ) {x : G}
    (allowed : x∈allowedBetween A B A' B' A' B' l i) : x∈A'⊔B' := by
  by_cases first : i=0
  · exact (le_sup_left : A'≤A'⊔B') (by simpa [allowedBetween,first] using allowed)
  by_cases last : i=2*l+1
  · exact (le_sup_right : B'≤A'⊔B') (by simpa [allowedBetween,first,last] using allowed)
  have mem : x∈alternatingGroup A' B' i := (show x∈alternatingGroup A' B' i ∧
      x∉alternatingGroup A B (i+1) by simpa [allowedBetween,first,last] using allowed).1
  by_cases even : i%2=0
  · exact (le_sup_left : A'≤A'⊔B') (by simpa [alternatingGroup,even] using mem)
  · exact (le_sup_right : B'≤A'⊔B') (by simpa [alternatingGroup,even] using mem)

/-- Deep quasiconvex refinements sharing the original intersection
generate a quasiconvex subgroup. -/
theorem quasiconvex_join_of_deep_refinements (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (A B A' B' : Subgroup G) (a : A'≤A) (b : B'≤B) (aI : A⊓B≤A') (bI : A⊓B≤B')
    (turns : ∀ i, JunctionBound m (alternatingGroup A B i) (alternatingGroup A B (i+1)) K)
    {P Q : ℕ} (qcA : IsQuasiconvex m A' P) (qcB : IsQuasiconvex m B' Q)
    (deep : DeepOutsideIntersection m A B A' B' (K+2*C)) :
    ∃ N, IsQuasiconvex m (A'⊔B') N := by
  let D := wordDistance m
  let S : Subgroup G := A'⊔B'
  let R := max P Q
  let bound := R+3*(K+3*C)+5*C
  have fromOne (g : G) (hg : g∈S) : ArcNear D S 1 g bound := by
    have spell : ∃ x∈A', ∃ y∈B', ∃ z : S, x*z.val*y=g :=
      ⟨1,A'.one_mem,1,B'.one_mem,⟨g,hg⟩,by simp⟩
    obtain ⟨l,f,read,allow,corners⟩ := normalized_between m A B A' B' A' B' a b le_rfl le_rfl aI bI K turns g spell
    let n := 2*l+2
    let p := orderedPrefix f
    have factor (i) (hi : i<n) : f i∈S := allowed_refined_mem_join A B A' B' l i (allow i hi)
    have vertices (i) (hi : i≤n) : p i∈S := by
      induction i with
      | zero => exact S.one_mem
      | succ i ih => exact S.mul_mem (ih (by omega)) (factor i (by omega))
    have linkA (i) (hi : i<n) (found : f i∈A') : ArcNear D S (p i) (p (i+1)) R := by
      have s := coset_link m A' S P 0 qcA (fun x hx => ⟨x,(le_sup_left : A'≤S) hx,by rw [D.refl]⟩)
        (p i) (vertices i (by omega)) 1 (f i) A'.one_mem found
      have usable : ArcNear D S (p i) (p (i+1)) P := by
        change ArcNear (wordDistance m) S (p i) (p i*f i) P
        simpa only [mul_one,Nat.add_zero] using s
      exact arc_mono usable (Nat.le_max_left ..)
    have linkB (i) (hi : i<n) (found : f i∈B') : ArcNear D S (p i) (p (i+1)) R := by
      have s := coset_link m B' S Q 0 qcB (fun x hx => ⟨x,(le_sup_right : B'≤S) hx,by rw [D.refl]⟩)
        (p i) (vertices i (by omega)) 1 (f i) B'.one_mem found
      have usable : ArcNear D S (p i) (p (i+1)) Q := by
        change ArcNear (wordDistance m) S (p i) (p i*f i) Q
        simpa only [mul_one,Nat.add_zero] using s
      exact arc_mono usable (Nat.le_max_right ..)
    have links (i : ℕ) (hi : i<n) : ArcNear D S (p i) (p (i+1)) R := by
      have raw := allow i hi
      by_cases first : i=0
      · exact linkA i hi (by simpa [allowedBetween,first] using raw)
      by_cases last : i=2*l+1
      · exact linkB i hi (by simpa [allowedBetween,first,last] using raw)
      have inside : f i∈alternatingGroup A' B' i :=
        (show f i∈alternatingGroup A' B' i ∧ f i∉alternatingGroup A B (i+1) by
          simpa [allowedBetween,first,last] using raw).1
      by_cases even : i%2=0
      · exact linkA i hi (by simpa [alternatingGroup,even] using inside)
      · exact linkB i hi (by simpa [alternatingGroup,even] using inside)
    have length := near_with_long_interiors (OrdinaryHyperbolicity.geodesic m) C K R hyp S p n
      (by dsimp [n]; omega) corners (between_step_long m A B A' B' A' B' _ l deep f allow) links
    have eq : p n=g := read
    rwa [eq] at length
  refine ⟨bound,?_⟩
  intro arc fromS toS i hi
  let translated := translateArc m arc.first⁻¹ arc
  have first : translated.first=1 := inv_mul_cancel _
  have last : translated.last=arc.first⁻¹*arc.last := rfl
  obtain ⟨x,hx,close⟩ := fromOne _ (S.mul_mem (S.inv_mem fromS) toS) translated first last i hi
  refine ⟨arc.first*x,S.mul_mem fromS hx,?_⟩
  have e := MullerSchupp.CenterGeometry.dist_translate m.norm arc.first (translated.v i) x
  change D.d (arc.first*(arc.first⁻¹*arc.v i)) (arc.first*x)=D.d (translated.v i) x at e
  rw [mul_inv_cancel_left] at e
  exact e.trans_le close

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.no_short_new_between_products
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.quasiconvex_join_of_deep_refinements
