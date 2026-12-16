import WNGeometryRayTopology

/-! The identity on the ordinary Cayley vertices gives a continuous
injection from the subspace of nonperipheral ordinary boundary points to
the sequence boundary of the electric Cayley graph. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.SequenceBoundary WellNestedWordProblem.Geometry.ElectricAdmissible
open Filter Set
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

abbrev Safe (m:Marking ev) (P:Presentation A) :=
  {p:RayBoundary.Boundary (wordDistance m) (1:G) // ¬PeripheralRay m P (RayBoundary.repr p).pt}

theorem comparison (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (B:Nat)
    (bottleneck:Bottleneck (graph m P).Adj (metric m P) B) :
    ∃f:Safe m P → SequenceBoundary.Boundary (geodesic_graph m P) bottleneck 1,Continuous f ∧ Function.Injective f := by
  classical
  let O := wordDistance m
  let E := metric m P
  let D := geodesic_graph m P
  let Z := SequenceBoundary.Boundary D bottleneck 1
  let r (p:Safe m P) := RayBoundary.repr p.val
  obtain ⟨L,track⟩ := ordinary_tracks_electric m P sound big embedded C hyp
  obtain ⟨Ce,eHyp⟩ := embedded.1
  have eg := electric_geodesics m P
  have contract := ElectricTracking.contracting m P
  have escapes (p:Safe m P) (n:Nat) : ∃t,n≤E.d 1 ((r p).pt t) := by
    obtain ⟨t,bound⟩ := escapes_balls m P sound big embedded C hyp (r p).pt (r p).start (r p).iso p.property n 1
    exact ⟨t,(bound t le_rfl).le⟩
  let seq (p:Safe m P) : SequenceBoundary.Sequence E 1 := ⟨(r p).pt,by
    intro n; obtain ⟨t,size⟩ := escapes p (n+2*L)
    refine ⟨t,?_⟩; intro i j ti tj
    exact electric_depth eg L track contract (r p) (r p) t i j ti tj 0 n (by rw [O.refl]) (by simpa using size)⟩
  let rel := SequenceBoundary.relation D bottleneck (1:G)
  let f (p:Safe m P) : Z := Quotient.mk rel (seq p)
  have equiv₁ (p:Safe m P) : SequenceBoundary.equivalent E 1 (Quotient.out (f p)) (seq p) :=
    Quotient.exact (s:=rel) (Quotient.out_eq (f p))
  have equiv₂ (p:Safe m P) : SequenceBoundary.equivalent E 1 (seq p) (Quotient.out (f p)) :=
    Quotient.exact (s:=rel) (Quotient.out_eq (f p)).symm
  refine ⟨f,?_,?_⟩
  · apply continuous_def.mpr
    intro U openU
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨k,upto⟩ := openU (f p) hp
    let n := k+Ce+Ce
    obtain ⟨t,bigT⟩ := escapes p (n+2*L+2*C)
    have neighbourhood : {q:Safe m P | RayBoundary.Close p.val q.val t}∈nhds p :=
      continuous_subtype_val.continuousAt (cone_nhds C hyp p.val t)
    apply Filter.mem_of_superset neighbourhood
    intro q close
    apply upto (f q)
    have sync := synchronized C hyp (r p) (r q) t close
    have center : EventuallyBoth (Deep E 1 n) (seq p).val (seq q).val :=
      ⟨t,fun i j ti tj=>electric_depth eg L track contract (r p) (r q) t i j ti tj (2*C) n sync bigT⟩
    change EventuallyBoth (Deep E 1 k) (Quotient.out (f p)).val (Quotient.out (f q)).val
    exact both_comp Ce eHyp 1 k (equiv₁ p (k+Ce)) (both_comp Ce eHyp 1 (k+Ce) center (equiv₂ q n))
  · intro p q eq
    have equivalent : SequenceBoundary.equivalent E 1 (seq p) (seq q) := Quotient.exact (s:=rel) eq
    have same : Same (r p) (r q) := by
      refine ⟨2*C,?_⟩
      intro k
      apply synchronized C hyp (r p) (r q) k
      obtain ⟨n,larger⟩ := equivalent (k+C+L+1)
      exact ⟨n,fun i j si sj=>ordinary_depth (OrdinaryHyperbolicity.geodesic m) eg C L hyp contract track
        1 _ _ k (larger i j si sj)⟩
    apply Subtype.ext
    exact (point_repr p.val).symm.trans ((Quotient.sound (s:=equivalence O 1) same).trans (point_repr q.val))

theorem nonperipheral_totally_separated (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (B:Nat)
    (bottleneck:Bottleneck (graph m P).Adj (metric m P) B) : TotallySeparatedSpace (Safe m P) := by
  obtain ⟨f,continuous,inject⟩ := comparison m P sound big embedded C hyp B bottleneck
  let Z := SequenceBoundary.Boundary (geodesic_graph m P) bottleneck 1
  have _ : TotallySeparatedSpace Z := SequenceBoundary.totally_separated (geodesic_graph m P) bottleneck 1
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y ne
  obtain ⟨U,cl,inc,avoid⟩ := (totallySeparatedSpace_iff_exists_isClopen.mp (inferInstance : TotallySeparatedSpace Z))
    (show f x≠f y from fun eq=>ne (inject eq))
  exact ⟨f ⁻¹' U,cl.preimage continuous,inc,avoid⟩

#print axioms comparison
#print axioms nonperipheral_totally_separated
end WellNestedWordProblem.Geometry.RayBoundary
