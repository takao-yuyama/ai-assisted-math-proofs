import WNGeometryQuasiconvexJunctions
import WNGeometryBrokenLinkLengths
import WNGeometryAlternatingQuasiconvex

/-! Normalizing each syllable at its right junction leaves the
ordered product unchanged. The junction subgroups can vary. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {G T : Type} [GroupLaw G] {ev : T → G}
attribute [local instance] Electric.Combing.toGroup

def orderedPrefix (f : ℕ → G) : ℕ → G
  | 0 => 1
  | i+1 => orderedPrefix f i*f i

/-- Insert a junction-group element and its inverse between
consecutive factors so that each factor is shortest in the relevant
right coset. The endpoints of the product are unchanged. -/
theorem normalized_junctions (m : Marking ev) (I : ℕ → Subgroup G) (f : ℕ → G) (n : ℕ) :
    ∃ k : ℕ → G, k 0 = 1 ∧ k n = 1 ∧ (∀ i, k (i+1) ∈ I i) ∧
    ∀ i, i+1<n → ∀ a ∈ I i,
      (wordDistance m).d 1 ((k i)⁻¹*f i*k (i+1)) ≤
        (wordDistance m).d 1 (((k i)⁻¹*f i*k (i+1))*a) := by
  classical
  let D := wordDistance m
  choose select source optimal using fun (i : ℕ) (x : G) => nearest_right_coset m (I i) x
  let k : ℕ → G := Nat.rec 1 fun i prev =>
    if i+1 < n then select i (prev⁻¹*f i) else 1
  have boundary : k n = 1 := by
    cases n with
    | zero => rfl
    | succ i => change (if i+1 < i+1 then _ else _) = _; simp
  refine ⟨k,rfl,boundary,?_,?_⟩
  · intro i
    change (if i+1 < n then select i ((k i)⁻¹*f i) else 1) ∈ I i
    split
    · exact source _ _
    · exact (I i).one_mem
  · intro i hi a ha
    let x := (k i)⁻¹*f i
    let z := select i x
    have eq : k (i+1) = z := by
      change (if i+1 < n then z else 1) = z
      simp [hi]
    rw [eq]
    change D.d 1 (x*z) ≤ D.d 1 (x*z*a)
    simpa only [mul_assoc] using optimal i x (z*a) ((I i).mul_mem (source _ _) ha)

theorem ordered_prefix_of_junction_change (f k : ℕ → G) (first : k 0 = 1) (n : ℕ) :
    orderedPrefix (fun i => (k i)⁻¹*f i*k (i+1)) n = orderedPrefix f n*k n := by
  induction n with
  | zero => simp only [orderedPrefix,first,mul_one]
  | succ i ih => simp only [orderedPrefix,ih]; group

/-- Quasiconvexity of a finite-index subgroup in the original word
metric follows from the uniform distance to that subgroup. -/
theorem finite_index_in_ambient_is_quasiconvex (m : Marking ev) (H : Subgroup G)
    {J : Subgroup G} (inc : J ≤ H) [(J.subgroupOf H).FiniteIndex]
    {R : ℕ} (qc : IsQuasiconvex m H R) : ∃ Q, IsQuasiconvex m J Q := by
  obtain ⟨S,near⟩ := finite_index_near m H (J.subgroupOf H)
  refine ⟨R+S,?_⟩
  intro p fromJ toJ i hi
  obtain ⟨x,hx,close⟩ := qc p (inc fromJ) (inc toJ) i hi
  obtain ⟨y,hy,through⟩ := near x hx
  have inside : y∈J := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact hz
  exact ⟨y,inside,((wordDistance m).triangle (p.v i) x y).trans (Nat.add_le_add close through)⟩

private theorem prefix_distance (m : Marking ev) (f : ℕ → G) (i : ℕ) :
    (wordDistance m).d (orderedPrefix f i) (orderedPrefix f (i+1)) = (wordDistance m).d 1 (f i) := by
  change (wordDistance m).d (orderedPrefix f i) (orderedPrefix f i*f i) = _
  have eq := MullerSchupp.CenterGeometry.dist_translate m.norm (orderedPrefix f i) 1 (f i)
  change (wordDistance m).d (orderedPrefix f i*1) (orderedPrefix f i*f i) = _ at eq
  rwa [mul_one] at eq

theorem normalized_factors_give_corners (m : Marking ev) (K : ℕ)
    (f : ℕ → G) (n : ℕ)
    (small : ∀ i, i+2≤n → (wordDistance m).d 1 (f i)⁻¹+(wordDistance m).d 1 (f (i+1)) ≤
      (wordDistance m).d (f i)⁻¹ (f (i+1))+K) :
    Corners (wordDistance m) (orderedPrefix f) (fun _ => K) n := by
  let D := wordDistance m
  intro i hi
  have left : orderedPrefix f (i+1)*(f i)⁻¹ = orderedPrefix f i := by simp [orderedPrefix]
  have across := MullerSchupp.CenterGeometry.dist_translate m.norm (orderedPrefix f (i+1)) (f i)⁻¹ (f (i+1))
  change D.d (orderedPrefix f (i+1)*(f i)⁻¹) (orderedPrefix f (i+2)) = _ at across
  rw [left] at across
  have inv := MullerSchupp.CenterGeometry.dist_translate m.norm (f i) 1 (f i)⁻¹
  change D.d (f i*1) (f i*(f i)⁻¹) = D.d 1 (f i)⁻¹ at inv
  rw [mul_one,mul_inv_cancel,D.symm (f i) 1] at inv
  change D.d (orderedPrefix f i) (orderedPrefix f (i+1)) +
    D.d (orderedPrefix f (i+1)) (orderedPrefix f (i+2)) ≤ D.d (orderedPrefix f i) (orderedPrefix f (i+2))+K
  rw [prefix_distance m f i,prefix_distance m f (i+1),across,inv]
  exact small i hi

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.normalized_junctions
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.normalized_factors_give_corners
