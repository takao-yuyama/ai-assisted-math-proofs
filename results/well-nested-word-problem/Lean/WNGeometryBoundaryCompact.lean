import WNGeometryCountableBoundary
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! The actual ray boundary with its Gromov-product topology is compact
metrizable. Finite ordinary balls provide simultaneous coordinate limits
in any ultrafilter. Open interiors of finite-radius eyelets form a
countable basis. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.SequenceBoundary Filter Set Topology TopologicalSpace
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem checkpoint {X:Type} {D:Distance X} {o:X} (r s:Ray D o) (t d k:Nat) (near:D.d (r.pt t) (s.pt t)≤d)
    (room:k+d≤t) : EventuallyBoth (Deep D o k) r.pt s.pt := by
  refine ⟨t,?_⟩
  intro i j hi hj
  have l := D.triangle (r.pt i) (r.pt t) (s.pt t)
  rw [D.symm (r.pt i) (r.pt t),r.iso t i hi] at l
  have h := D.triangle (r.pt i) (s.pt t) (s.pt j)
  rw [s.iso t j hj] at h
  unfold Deep; rw [r.rad,s.rad]; omega

theorem compact_boundary (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) :
    CompactSpace (RayBoundary.Boundary (wordDistance m) (1:G)) := by
  classical
  let O := wordDistance m
  let X := RayBoundary.Boundary O (1:G)
  apply isCompact_univ_iff.mp
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro F _
  have coords (n:Nat) : ∃g:G,∀ᶠp:X in F,(RayBoundary.repr p).pt n=g := by
    let B := (MullerSchupp.Treewidth.finiteBall m 1 n).toFinset
    have each : ∀ᶠp:X in F,∃g∈(B:Set G),(RayBoundary.repr p).pt n=g :=
      .of_forall (fun p=>⟨_,List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ n ((RayBoundary.repr p).rad n).le),rfl⟩)
    obtain ⟨g,_,hg⟩ := (Ultrafilter.eventually_exists_mem_iff B.finite_toSet).mp each
    exact ⟨g,hg⟩
  choose f steady using coords
  let r : Ray O (1:G) := {
    pt := f
    start := by obtain ⟨p,e⟩ := (steady 0).exists; exact e.symm.trans (RayBoundary.repr p).start
    iso := by
      intro i j ij; obtain ⟨p,ei,ej⟩ := ((steady i).and (steady j)).exists
      rw [←ei,←ej]; exact (RayBoundary.repr p).iso i j ij }
  let p := point r
  have same : Same (RayBoundary.repr p) r := Quotient.exact (s:=equivalence O 1) (point_repr p)
  have bounded := uniform_same C hyp (RayBoundary.repr p) r same
  refine ⟨p,trivial,?_⟩
  apply (nhds_basis_opens p).ge_iff.mpr
  rintro U ⟨pU,ou⟩
  obtain ⟨k,within⟩ := ou p pU
  let t := k+2*C
  filter_upwards [steady t] with q qval
  apply within q
  apply checkpoint (RayBoundary.repr p) (RayBoundary.repr q) t (2*C) k _ le_rfl
  rw [qval]; exact bounded t

private theorem reverseClose {X:Type} {D:Distance X} {o:X} (a b:RayBoundary.Boundary D o)
    {k:Nat} (h:RayBoundary.Close a b k) : RayBoundary.Close b a k := by
  obtain ⟨n,far⟩ := h
  refine ⟨n,?_⟩; intro i j hi hj
  have e := far j i hj hi
  unfold Deep at e ⊢; rw [D.symm]; omega

theorem hausdorff_boundary (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) :
    T2Space (RayBoundary.Boundary (wordDistance m) (1:G)) := by
  let O := wordDistance m
  constructor; intro p q ne
  have sep : ∃k,¬RayBoundary.Close p q k := by
    by_contra! overlap
    have same : Same (RayBoundary.repr p) (RayBoundary.repr q) :=
      ⟨2*C,fun k=>synchronized C hyp _ _ k (overlap k)⟩
    exact ne ((point_repr p).symm.trans ((Quotient.sound (s:=equivalence O 1) same).trans (point_repr q)))
  obtain ⟨k,away⟩ := sep
  let U := {z | RayBoundary.Close p z (k+C)}
  let V := {z | RayBoundary.Close q z (k+C)}
  refine ⟨interior U,interior V,isOpen_interior,isOpen_interior,
    mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp p _),mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp q _),?_⟩
  apply Set.disjoint_left.mpr
  intro z hu hv
  have left : z∈U := interior_subset hu
  have right : z∈V := interior_subset hv
  exact away (both_comp C hyp 1 k left (reverseClose q z right))

theorem second_countable_boundary (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) :
    SecondCountableTopology (RayBoundary.Boundary (wordDistance m) (1:G)) := by
  classical
  let O := wordDistance m
  let X := RayBoundary.Boundary O (1:G)
  let _ : Finite T := Finite.of_surjective (fun a:{t:T // t∈m.letters}=>a.val) (fun t=>⟨⟨t,m.all t⟩,rfl⟩)
  let _ : Countable G := (show Function.Surjective (MullerSchupp.GrammarDifferences.read ev) from m.generates).countable
  let patch (t:Nat×G) : Set X := {q | O.d t.2 ((RayBoundary.repr q).pt t.1)≤2*C}
  let all := Set.range (fun t=>interior (patch t))
  have basis : IsTopologicalBasis all := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨t,rfl⟩; exact isOpen_interior
    · intro p U member openness
      obtain ⟨k,near⟩ := openness p member
      let t := k+2*C
      let v := (RayBoundary.repr p).pt t
      refine ⟨interior (patch (t,v)),⟨(t,v),rfl⟩,?_,?_⟩
      · apply mem_interior_iff_mem_nhds.mpr
        exact Filter.mem_of_superset (cone_nhds C hyp p t) (fun q h=>synchronized C hyp _ _ t h)
      · intro q belongs
        exact near q (checkpoint (RayBoundary.repr p) (RayBoundary.repr q) t (2*C) k (show q∈patch (t,v) from interior_subset belongs) le_rfl)
  exact basis.secondCountableTopology (Set.countable_range _)

theorem compact_metrizable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) :
    CompactSpace (RayBoundary.Boundary (wordDistance m) (1:G)) ∧
      MetrizableSpace (RayBoundary.Boundary (wordDistance m) (1:G)) := by
  let X := RayBoundary.Boundary (wordDistance m) (1:G)
  let _ : CompactSpace X := compact_boundary m C hyp
  let _ : T2Space X := hausdorff_boundary m C hyp
  let _ : SecondCountableTopology X := second_countable_boundary m C hyp
  exact ⟨inferInstanceAs (CompactSpace X),inferInstanceAs (MetrizableSpace X)⟩

#print axioms compact_metrizable
end WellNestedWordProblem.Geometry.RayBoundary
