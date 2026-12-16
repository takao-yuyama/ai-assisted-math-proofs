import WNBoundaryChainRefinement
import Mathlib.Topology.Separation.Profinite

namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary Relation Set Filter Topology
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem compact_gap (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {S Z:Set (Boundary (wordDistance m) (1:G))} (compact:IsCompact S) (closed:IsClosed Z) (sep:Disjoint S Z) :
    ∃K:Nat,∀x∈S,∀y∈Z,¬Close x y K := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  have local_ (p:S) : ∃k:Nat,∀q:X,Close p.val q k → q∉Z :=
    closed.isOpen_compl p.val (fun h=>Set.disjoint_left.mp sep p.property h)
  choose depth safe using local_
  let U (v:S) := interior {q:X | Close v.val q (depth v+C)}
  have cover : S⊆⋃v:S,U v := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp x _)⟩
  obtain ⟨s,full⟩ := compact.elim_finite_subcover U (fun _=>isOpen_interior) cover
  refine ⟨s.sup depth+C,?_⟩
  intro x hx y hy close
  obtain ⟨v,hv,near⟩ := mem_iUnion₂.mp (full hx)
  have l : Close v.val x (depth v+C) := (show x∈{y:X | Close v.val y (depth v+C)} from interior_subset near)
  exact safe v y (both_comp C hyp 1 (depth v) l (both_mono (Nat.add_le_add_right (Finset.le_sup hv) C) close)) hy

private theorem in_component (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (A:Set (Boundary (wordDistance m) (1:G))) (closed:IsClosed A) (p q:A) (n:Nat)
    (inside:∀y,Close p.val y n → y∈A)
    (paths:∀k:Nat,ReflTransGen (AnchoredStep p.val n k) p.val q.val) : q∈connectedComponent p := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  let _ : CompactSpace X := compact_boundary m C hyp
  let _ : T2Space X := hausdorff_boundary m C hyp
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp closed.isCompact
  rw [connectedComponent_eq_iInter_isClopen]
  apply mem_iInter.mpr
  rintro ⟨U,cl,pU⟩
  let S:Set X := Subtype.val '' U
  let Z:Set X := Subtype.val '' Uᶜ
  have sep : Disjoint S Z := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact hv (Subtype.ext eq ▸ hu)
  have cs : IsCompact S := cl.isClosed.isCompact.image continuous_subtype_val
  have cz : IsClosed Z := (cl.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨k,uniform⟩ := compact_gap m C hyp cs cz sep
  have keep {x y:X} (h:AnchoredStep p.val n k x y) (hx:x∈S) : y∈S := by
    let v:A := ⟨y,inside y h.2.2⟩
    by_cases mem:v∈U
    · exact ⟨v,mem,rfl⟩
    exact False.elim (uniform x hx y ⟨v,mem,rfl⟩ h.1)
  have propagate {x y:X} (path:ReflTransGen (AnchoredStep p.val n k) x y) (hx:x∈S) : y∈S := by
    induction path with
    | refl => exact hx
    | tail _ next ih => exact keep next ih
  obtain ⟨v,hv,eq⟩ := propagate (paths k) ⟨p,pU,rfl⟩
  exact Subtype.ext eq ▸ hv

theorem locally_connected_of_detours (m:Marking ev) (C A:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (ann:AnnularPaths (wordDistance m) 1 A) :
    LocallyConnectedSpace (Boundary (wordDistance m) (1:G)) := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  let _ : CompactSpace X := compact_boundary m C hyp
  let _ : T2Space X := hausdorff_boundary m C hyp
  obtain ⟨B,refine_⟩ := refined_from_detours m C A (C+1) hyp unb ann
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro p U neigh
  obtain ⟨K,Knh,Kcl,sub⟩ := exists_mem_nhds_isClosed_subset neigh
  obtain ⟨W,wk,op,wp⟩ := mem_nhds_iff.mp Knh
  obtain ⟨n,entry⟩ := op p wp
  have inside : ∀y:X,Close p y n→y∈K := fun y h=>wk (entry y h)
  let pk:K := ⟨p,wk wp⟩
  let Z:Set X := Subtype.val '' connectedComponent pk
  refine ⟨Z,?_,isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_⟩
  · apply Filter.mem_of_superset (cone_nhds C hyp p (n+C+B))
    intro q near
    let qk:K := ⟨q,inside q (both_mono (by omega) near)⟩
    exact ⟨qk,in_component m C hyp K Kcl pk qk n inside (fun k=>all_meshes C B hyp refine_ n k p q near),rfl⟩
  · rintro _ ⟨z,_,rfl⟩; exact sub z.property

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.locally_connected_of_detours
