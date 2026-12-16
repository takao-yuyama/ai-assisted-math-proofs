import WNGeometryPairFundamentalDomain

/-! Modulo the stabilizing cyclic action there are finitely many
translates of the pole pair that straddle its two invariant sides. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def Straddles {X:Type} [TopologicalSpace X] {p q:X} (S:BoundarySides p q) (Z:Set X) :=
  (Z∩S.left).Nonempty ∧ (Z∩S.right).Nonempty

theorem straddling_reps_between (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)} (ne:p≠q)
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    {t:G} (ti:Function.Injective (fun z:Int=>t^z)) {r s:Boundary (wordDistance m) (1:G)}
    (tp:Shadows m (repr r) (fun n=>t^n)) (tq:Shadows m (repr s) (fun n=>t⁻¹^n))
    (S:BoundarySides p q) (stable:∀k:Int,∀x,(boundaryAction m C hyp (h^k)) x∈S.left ↔ x∈S.left) :
    ∃ds:List G,(∀d∈ds,(boundaryAction m C hyp d) '' ({r,s}:Set _)≠{p,q}) ∧
      ∀g:G,Straddles S ((boundaryAction m C hyp g) '' ({r,s}:Set _)) →
        ∃d∈ds,∃k:Int,(boundaryAction m C hyp (h^k*g)) '' ({r,s}:Set _)=(boundaryAction m C hyp d) '' {r,s} := by
  classical
  let X:=Boundary (wordDistance m) (1:G); let α:=boundaryAction m C hyp; let P:=({r,s}:Set X)
  let _ : T2Space X:=hausdorff_boundary m C hyp
  let _ : CompactSpace X:=compact_boundary m C hyp
  obtain ⟨K,compact,inside,hit⟩:=cocompact_punctured_pair m C hyp inj ne pos neg
  let A:=K∩S.rightᶜ; let B:=S.leftᶜ
  have dis:Disjoint A B := Set.disjoint_left.mpr (fun x xa xb => xb ((show x∈S.left∪S.right from S.cover ▸ inside xa.1).resolve_right xa.2))
  let F: Set (Set X):={Z | (∃g:G,Z=α g '' P) ∧ (Z∩A).Nonempty ∧ (Z∩B).Nonempty}
  have finite:F.Finite := finitely_many_pole_pairs m C hyp ti tp tq (compact.inter_right S.openRight.isClosed_compl) S.openLeft.isClosed_compl.isCompact dis
  let _ : Finite F := finite.to_subtype
  let _ : Fintype F := Fintype.ofFinite F
  let rep (v:F):G:=Classical.choose v.property.1
  have spec (v:F):v.val=α (rep v) '' P := Classical.choose_spec v.property.1
  let ds:=Finset.univ.toList.map rep
  refine ⟨ds,?_,?_⟩
  · intro d hd same
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hd
    obtain ⟨x,xv,xa⟩:=v.property.2.1
    have ve:v.val=({p,q}:Set X) := (spec v).trans same
    have xP:x∈({p,q}:Set X) := ve ▸ xv
    exact inside xa.1 xP
  · intro g straddle
    obtain ⟨⟨l,lg,ll⟩,⟨r,rg,rr⟩⟩:=straddle
    have lp:l∈({p,q}:Set X)ᶜ := S.cover ▸ (show l∈S.left∪S.right from Or.inl ll)
    obtain ⟨k,into⟩:=hit l lp
    let Z:=α (h^k*g) '' P
    have push (x:X) (xg:x∈α g '' P) : α (h^k) x∈Z := by
      obtain ⟨a,pa,rfl⟩:=xg; exact ⟨a,pa,by rw [map_mul,Homeomorph.mul_apply]⟩
    have within:Z∈F := ⟨⟨_,rfl⟩,⟨_,push l lg,into,Set.disjoint_left.mp S.disjoint ((stable k l).mpr ll)⟩,
      ⟨_,push r rg,fun bad=>Set.disjoint_left.mp S.disjoint ((stable k r).mp bad) rr⟩⟩
    let v:F:=⟨Z,within⟩
    exact ⟨rep v,List.mem_map.mpr ⟨v,by simp,rfl⟩,k,spec v⟩


theorem straddling_reps (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)} (ne:p≠q)
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    (S:BoundarySides p q) (stable:∀k:Int,∀x,(boundaryAction m C hyp (h^k)) x∈S.left ↔ x∈S.left) :
    ∃ds:List G,(∀d∈ds,(boundaryAction m C hyp d) '' ({p,q}:Set _)≠{p,q}) ∧
      ∀g:G,Straddles S ((boundaryAction m C hyp g) '' ({p,q}:Set _)) →
        ∃d∈ds,∃k:Int,(boundaryAction m C hyp (h^k*g)) '' ({p,q}:Set _)=(boundaryAction m C hyp d) '' {p,q} :=
  straddling_reps_between m C hyp inj ne pos neg inj pos neg S stable

#print axioms straddling_reps
end WellNestedWordProblem.Geometry.RayBoundary
