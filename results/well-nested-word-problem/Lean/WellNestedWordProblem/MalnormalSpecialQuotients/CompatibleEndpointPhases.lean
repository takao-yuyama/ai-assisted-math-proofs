import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredDartReturnGate
import WellNestedWordProblem.MalnormalSpecialQuotients.IncidentDartFamilies

/-! Convert the two endpoint completions into the indexed
normal-cover data. At a common vertex both completions are
included in the prescribed finite depth. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls SimpleGraph
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}
variable (moves : WNPlane.TreeAction.Preserves G X)
variable (e : X.Dart)
local notation "q" => (fun b : Bool=>vertexClass G (chosenEndpoint e.fst e.snd b))
local notation "A" => (fun i : Orbit G V=>MulAction.stabilizer G i.out)
local notation "J" => (fun i : Orbit G V=>IncidentEnd e.fst e.snd i)
local notation "H" => (edgeGroup G e.fst e.snd)
local notation "d" => (fun i b=>markedIncidentDart moves e.adj i b)
local notation "f" => (fun i=>incidenceAt e.fst e.snd i)

def endpointFamilyAt {Y : Orbit G V→Type} (u v : V) (family : ∀ b : Bool,Y (vertexClass G (chosenEndpoint u v b)))
    (i : Orbit G V) (j : IncidentEnd u v i) : Y i :=
  j.property ▸ family j.val

local notation "subgroupFamily" => (endpointFamilyAt (Y := fun i => Subgroup (A i)) e.fst e.snd)

structure AmbientPhaseReturn (b : Bool) (R : Subgroup H) where
  wallDeck : Subgroup (A (q b))
  vertexKernel : Subgroup (A (q b))
  fullKernel : Subgroup (A (q b))
  finite : fullKernel.FiniteIndex
  restriction : fullKernel.comap (endpointIncidence e.fst e.snd b)=R
  closed : ∀ k∈wallDeck,∀ x∈fullKernel,k*x*k⁻¹∈fullKernel
  controls : letI := incidentDartAction moves (q b).out
    ∀ (r : IncidentDart (X:=X) (q b).out) (x : A (q b)), x • r=r → x∈vertexKernel →
      (∀ k∈wallDeck,k • r≠d (q b) ⟨b,rfl⟩) → x∈fullKernel

private theorem endpoint_property_cases
    (predicate : ∀ i : Orbit G V, J i → Prop)
    (atEndpoint : ∀ b : Bool, predicate (q b) ⟨b,rfl⟩)
    (i : Orbit G V) (j : J i) : predicate i j :=
  @Eq.rec (Orbit G V) (q j.val) (fun i h => predicate i ⟨j.val,h⟩) (atEndpoint j.val) i j.property

private def endpointDepth (pre : ∀ b : Bool, Subgroup (A (q b))) (idx : ∀ b, (pre b).FiniteIndex)
    (b : Bool) (i : Orbit G V) : FiniteIndexNormalSubgroup (A i) := by
  classical
  let _ := idx b
  let N := FiniteIndexNormalSubgroup.ofSubgroup (pre b).normalCore
  exact if h : q b=i then h ▸ N else FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup (A i))

def commonReturnDepth (pre : ∀ b : Bool, Subgroup (A (q b))) (idx : ∀ b, (pre b).FiniteIndex)
    (given : ∀ i : Orbit G V,FiniteIndexNormalSubgroup (A i)) (i : Orbit G V) :
    FiniteIndexNormalSubgroup (A i) :=
  given i ⊓ (endpointDepth e pre idx false i ⊓ endpointDepth e pre idx true i)

theorem common_return_depth_le_given
    (pre : ∀ b : Bool, Subgroup (A (q b))) (idx : ∀ b, (pre b).FiniteIndex)
    (given : ∀ i : Orbit G V,FiniteIndexNormalSubgroup (A i)) (i : Orbit G V) :
    (commonReturnDepth e pre idx given i).toSubgroup≤(given i).toSubgroup :=
  fun _ h=>h.1

theorem common_return_depth_le_pre_normal_core
    (pre : ∀ b : Bool, Subgroup (A (q b))) (idx : ∀ b, (pre b).FiniteIndex)
    (given : ∀ i : Orbit G V,FiniteIndexNormalSubgroup (A i))
    (i : Orbit G V) (j : J i) :
    (commonReturnDepth e pre idx given i).toSubgroup≤(subgroupFamily pre i j).normalCore := by
  refine endpoint_property_cases e (fun i j =>
    (commonReturnDepth e pre idx given i).toSubgroup≤(subgroupFamily pre i j).normalCore) ?_ i j
  intro b
  cases b
  · intro k hk
    have chosen : k∈(endpointDepth e pre idx false (q false)).toSubgroup := hk.2.1
    simpa [endpointDepth, endpointFamilyAt] using chosen
  · intro k hk
    have chosen : k∈(endpointDepth e pre idx true (q true)).toSubgroup := hk.2.2
    simpa [endpointDepth, endpointFamilyAt] using chosen

set_option maxHeartbeats 1300000 in
theorem compatible_return_data_of_two_phases
    (pre : ∀ b : Bool, Subgroup (A (q b))) (idx : ∀ b, (pre b).FiniteIndex)
    (safe : WithoutInversions G X)
    (R : Subgroup H) (phase : ∀ b : Bool,AmbientPhaseReturn moves e b R)
    (given : ∀ i : Orbit G V,FiniteIndexNormalSubgroup (A i))
    (preEq : ∀ b, (phase b).vertexKernel=pre b)
    (deep : ∀ b, R≤(commonReturnDepth e pre idx given (q b)).toSubgroup.comap (endpointIncidence e.fst e.snd b)) :
    ∃ C : CompatibleReturnData e.fst e.snd, ∀ i b,
      C.trace≤(given i).toSubgroup.comap (f i b) := by
  let K := subgroupFamily (fun b=>(phase b).wallDeck)
  let B := subgroupFamily (fun b=>(phase b).vertexKernel)
  let W := subgroupFamily (fun b=>(phase b).fullKernel)
  have restriction : ∀ i (b : J i), (W i b).comap (f i b)=R :=
    endpoint_property_cases e (fun i b => (W i b).comap (f i b)=R) (fun b => (phase b).restriction)
  have Wfinite : ∀ i (b : J i), (W i b).FiniteIndex :=
    endpoint_property_cases e (fun i b => (W i b).FiniteIndex) (fun b => (phase b).finite)
  have closed : ∀ i (b : J i), ∀ k∈K i b,∀ x∈W i b,k*x*k⁻¹∈W i b :=
    endpoint_property_cases e (fun i b => ∀ k∈K i b,∀ x∈W i b,k*x*k⁻¹∈W i b)
      (fun b => (phase b).closed)
  have depth : ∀ i (b : J i), R≤(commonReturnDepth e pre idx given i).toSubgroup.comap (f i b) :=
    endpoint_property_cases e (fun i b => R≤(commonReturnDepth e pre idx given i).toSubgroup.comap (f i b)) deep
  have vertexRead : ∀ i (b : J i), B i b=subgroupFamily pre i b :=
    endpoint_property_cases e (fun i b => B i b=subgroupFamily pre i b) preEq
  have other (i : Orbit G V) : ∀ b c g, ¬(b=c ∧ g∈(K i b : Set (A i))*(f i c).range) →
      ∀ x : H,g*f i c x*g⁻¹∈B i b → g*f i c x*g⁻¹∈W i b := by
    let _ := incidentDartAction moves i.out
    refine all_other_returns_from_preferred_dart_avoidance (f i) (d i) (K i) (B i) (W i) ?_ ?_ ?_
    · intro b
      rw [TreeWalls.incidence_range_is_neighbor_edge_group]
      ext g
      exact ⟨fun h=>Subtype.ext (Dart.ext _ _ (Prod.ext h.1 h.2)),
        fun h=>⟨congrArg (fun k : IncidentDart (X:=X) i.out=>k.val.fst) h,
          congrArg (fun k : IncidentDart (X:=X) i.out=>k.val.snd) h⟩⟩
    · intro b c a same
      exact TreeWalls.incidence_neighbors_have_distinct_orbits e.fst e.snd safe e.adj i b c a
        (congrArg (fun k : IncidentDart (X:=X) i.out=>k.val.snd) same)
    · intro b r a fixes before avoids
      obtain ⟨b,h⟩ := b
      subst i
      exact (phase b).controls r a fixes before avoids
  refine ⟨{
    trace := R
    K := K, B := B, W := W
    finite := Wfinite
    reads := restriction
    closed := closed
    other := other
    deep := fun i b c h inside=>?_ },fun i b h inside=>?_⟩
  · rw [vertexRead]
    exact common_return_depth_le_pre_normal_core e pre idx given i b (depth i c inside)
  · exact common_return_depth_le_given e pre idx given i (depth i b inside)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.compatible_return_data_of_two_phases
