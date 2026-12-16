import WNGeometryInvariantSides

/-! Each rational endpoint of a cyclic cut pair is individually a
non-cut point. Any mixed pair of such endpoints again has both ends
in the closure of each complementary component. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

theorem puncture_connected {p q:X} (pq:p≠q)
    (lands:∀z∈({p,q}:Set X)ᶜ,q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ z)) :
    IsPreconnected ({p}:Set X)ᶜ := by
  let Y:=({p,q}:Set X)ᶜ; let O:=({p}:Set X)ᶜ
  have comp:O=connectedComponentIn O q:=by
    apply Subset.antisymm _ (connectedComponentIn_subset ..)
    intro z zo
    by_cases zq:z=q
    · subst z; exact mem_connectedComponentIn (show q∈O from pq.symm)
    have zy:z∈Y:=by simpa [Y] using And.intro (show z≠p from zo) zq
    let B:=connectedComponentIn Y z
    let D:=insert q B
    have conn:IsPreconnected D:=isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert ..)
      (Set.insert_subset (lands z zy) subset_closure)
    have sub:D⊆O:=by
      rintro u (rfl|ub); exact pq.symm; exact fun eq=>connectedComponentIn_subset _ _ ub (Or.inl eq)
    exact conn.subset_connectedComponentIn (Set.mem_insert ..) sub (Set.mem_insert_of_mem _ (mem_connectedComponentIn zy))
  change IsPreconnected O; rw [comp]; exact isPreconnected_connectedComponentIn

private theorem first_landing [T1Space X] [LocallyConnectedSpace X] {p q:X} (pq:p≠q)
    (connected:IsPreconnected ({q}:Set X)ᶜ) {z:X} (zy:z∈({p,q}:Set X)ᶜ) :
    p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ z) := by
  classical
  let Y:=({p,q}:Set X)ᶜ; let O:=({q}:Set X)ᶜ
  let B:=connectedComponentIn Y z
  have bz:z∈B:=mem_connectedComponentIn zy
  have inside:B⊆closure B∩Y:=fun _ h=>⟨subset_closure h,connectedComponentIn_subset _ _ h⟩
  have closed:closure B∩Y⊆B:=(isPreconnected_connectedComponentIn.subset_closure inside Set.inter_subset_left).subset_connectedComponentIn
    (inside bz) Set.inter_subset_right
  have bo:IsOpen B:=((Set.finite_singleton q).insert p).isClosed.isOpen_compl.connectedComponentIn
  by_contra miss
  change p∉closure B at miss
  have cover:O⊆B ∪ (closure B)ᶜ:=by
    intro y yo; by_cases h:y∈closure B
    · left; apply closed; refine ⟨h,?_⟩
      rintro (e|e)
      · exact miss ((congrArg (·∈closure B) e).mp h)
      · exact yo e
    · exact Or.inr h
  obtain ⟨y,_,inB,away⟩:=connected B (closure B)ᶜ bo isClosed_closure.isOpen_compl cover
    ⟨z,(fun e=>zy (Or.inr e)),bz⟩ ⟨p,pq,miss⟩
  exact away (subset_closure inB)

theorem mixed_component_lands [T1Space X] [LocallyConnectedSpace X] {p q:X} (pq:p≠q)
    (op:IsPreconnected ({p}:Set X)ᶜ) (oq:IsPreconnected ({q}:Set X)ᶜ) :
    ∀z∈({p,q}:Set X)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ z) ∧
      q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ z) := by
  intro z zy
  have swap:({q,p}:Set X)={p,q}:=by ext t; exact or_comm
  exact ⟨first_landing pq oq zy,by simpa only [swap] using first_landing pq.symm op (swap.symm ▸ zy)⟩

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem rational_punctures (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {c:G} {p q:Boundary (wordDistance m) (1:G)} (ne:p≠q)
    (ci:Function.Injective (fun z:Int=>c^z)) (cp:Shadows m (repr p) (fun n=>c^n))
    (cq:Shadows m (repr q) (fun n=>c⁻¹^n)) (cut:¬IsPreconnected ({p,q}:Set _)ᶜ)
    [ConnectedSpace (Boundary (wordDistance m) (1:G))] [LocallyConnectedSpace (Boundary (wordDistance m) (1:G))] :
    IsPreconnected ({p}:Set _)ᶜ ∧ IsPreconnected ({q}:Set _)ᶜ := by
  obtain ⟨_,_,_,cl,_,_⟩:=invariant_component_sides m C hyp ne ci cp cq cut
  have swap:({q,p}:Set (Boundary (wordDistance m) (1:G)))={p,q}:=by ext t; exact or_comm
  exact ⟨puncture_connected ne (fun z hz=>(cl z hz).2),
    puncture_connected ne.symm (fun z hz=>by simpa only [swap] using (cl z (swap ▸ hz)).1)⟩

#print axioms mixed_component_lands
#print axioms rational_punctures
end WellNestedWordProblem.Geometry.RayBoundary
