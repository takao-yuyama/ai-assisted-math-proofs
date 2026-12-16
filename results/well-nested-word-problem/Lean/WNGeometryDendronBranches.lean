import WNGeometryCutOrientationHulls
import WNGeometryBridgeSides

/-! In a compact locally connected continuum whose distinct points
admit singleton separators, an interior point of a minimal continuum
joining x to y separates those actual points in the ambient space. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X]

structure RootedBranch (u:X) where
  seam:X
  tip:X
  distinct:tip≠seam
  outside:u∉closure (punctureSide tip seam)

def RootedBranch.region {u:X} (B:RootedBranch u):Set X:=punctureSide B.tip B.seam

theorem RootedBranch.opened {u:X} (B:RootedBranch u):IsOpen B.region:=isClosed_singleton.isOpen_compl.connectedComponentIn

def RootedBranch.cut {u:X} (B:RootedBranch u):SingletonCut B.seam where
  left:=closure B.region
  right:=B.regionᶜ
  leftClosed:=isClosed_closure
  rightClosed:=B.opened.isClosed_compl
  cover:=by apply eq_univ_of_forall;intro x;by_cases h:x∈B.region;exact Or.inl (subset_closure h);exact Or.inr h
  seam:=by
    rw [show closure B.region=insert B.seam B.region from puncture_side_closure B.tip B.seam B.distinct]
    ext x;constructor
    · rintro ⟨h,notIn⟩;exact h.resolve_right notIn
    · rintro rfl
      exact ⟨Or.inl rfl,fun h=>connectedComponentIn_subset _ _ h rfl⟩
  leftOnly:=⟨B.tip,fun out=>out (mem_connectedComponentIn B.distinct)⟩
  rightOnly:=⟨u,B.outside⟩

theorem RootedBranch.comparable {u:X} (A B:RootedBranch u) (hit:(A.region∩B.region).Nonempty):
    A.region⊆B.region ∨ B.region⊆A.region:=by
  obtain ⟨v,av,bv⟩:=hit
  by_cases eq:A.seam=B.seam
  · left
    change v∈connectedComponentIn ({A.seam}:Set X)ᶜ A.tip at av
    change v∈connectedComponentIn ({B.seam}:Set X)ᶜ B.tip at bv
    change connectedComponentIn ({A.seam}:Set X)ᶜ A.tip⊆connectedComponentIn ({B.seam}:Set X)ᶜ B.tip
    rw [connectedComponentIn_eq av,connectedComponentIn_eq bv,eq]
  · have cmp:=A.cut.compatible B.cut eq
    change Compatible A.regionᶜᶜ B.regionᶜᶜ at cmp
    simp only [compl_compl] at cmp
    rcases cmp with dis|l|r|whole
    · exact False.elim (Set.disjoint_left.mp dis av bv)
    · exact Or.inl l
    · exact Or.inr r
    · have full:u∈A.region∪B.region:=whole ▸ mem_univ _
      exact False.elim (full.elim (fun a=>A.outside (subset_closure a)) (fun b=>B.outside (subset_closure b)))

private def componentBranch (u t p:X) (tp:t≠p) (up:u≠p) (notIn:u∉punctureSide t p):RootedBranch u where
  seam:=p
  tip:=t
  distinct:=tp
  outside:=by rw [puncture_side_closure t p tp];rintro (e|inR);exact up e;exact notIn inR

variable (split:∀x y:X,x≠y→∃(p:X)(A:SingletonCut p),x∈A.rightᶜ ∧ y∈A.leftᶜ)

include split

private theorem branch_contains (u t:X) (ne:t≠u):∃B:RootedBranch u,t∈B.region:=by
  obtain ⟨p,A,tl,ur⟩:=split t u ne
  have pin:p∈A.left∩A.right:=A.seam ▸ mem_singleton _
  have tp:t≠p:=fun e=>tl (e ▸ pin.2)
  have up:u≠p:=fun e=>ur (e ▸ pin.1)
  have tu:t∈punctureSide t p:=mem_connectedComponentIn tp
  have stays:punctureSide t p⊆A.left:=A.side_subset_of_avoiding _ isPreconnected_connectedComponentIn
    (fun h=>connectedComponentIn_subset _ _ h rfl) ⟨t,tu,(show t∈A.left∪A.right from A.cover ▸ mem_univ _).resolve_right tl⟩
  exact ⟨componentBranch u t p tp up (fun ut=>ur (stays ut)),tu⟩

theorem same_component_branch {x y u:X} (xu:x≠u) (yc:y∈punctureSide x u):
    ∃B:RootedBranch u,x∈B.region ∧ y∈B.region:=by
  classical
  let U:=⋃(B:RootedBranch u)(_ : x∈B.region),B.region
  let V:=⋃(B:RootedBranch u)(_ : Disjoint B.region U),B.region
  have openU:IsOpen U:=isOpen_iUnion (fun b=>isOpen_iUnion (fun _=>b.opened))
  have openV:IsOpen V:=isOpen_iUnion (fun b=>isOpen_iUnion (fun _=>b.opened))
  have dis:Disjoint U V:=by
    apply Set.disjoint_left.mpr
    intro t tu tv;obtain ⟨b,apart,tb⟩:=mem_iUnion₂.mp tv;exact Set.disjoint_left.mp apart tb tu
  have cov:({u}:Set X)ᶜ⊆U∪V:=by
    intro t tu
    by_cases yes:t∈U
    · exact Or.inl yes
    obtain ⟨b,tb⟩:=branch_contains split u t tu
    right;apply mem_iUnion₂.mpr;refine ⟨b,?_,tb⟩
    apply Set.disjoint_left.mpr;intro z zb zu
    obtain ⟨a,xa,za⟩:=mem_iUnion₂.mp zu
    rcases b.comparable a ⟨z,zb,za⟩ with l|r
    · exact yes (mem_iUnion₂.mpr ⟨a,xa,l tb⟩)
    · exact yes (mem_iUnion₂.mpr ⟨b,r xa,tb⟩)
  obtain ⟨a,xa⟩:=branch_contains split u x xu
  have inU:x∈U:=mem_iUnion₂.mpr ⟨a,xa,xa⟩
  have inC:x∈punctureSide x u:=mem_connectedComponentIn xu
  have all:punctureSide x u⊆U∪V:=(connectedComponentIn_subset _ _).trans cov
  have e:punctureSide x u∩(U∩V)=∅:=by rw [dis.inter_eq,inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn _ _ openU openV all e with l|r
  · obtain ⟨b,bx,by_⟩:=mem_iUnion₂.mp (l yc);exact ⟨b,bx,by_⟩
  · exact False.elim (Set.disjoint_left.mp dis inU (r inC))

theorem minimal_bridge_cut {x y u:X} {K:Set X} (minimal:Minimal (Bridge x y) K)
    (inK:u∈K) (ux:u≠x) (uy:u≠y):∃A:SingletonCut u,x∈A.rightᶜ ∧ y∈A.leftᶜ:=by
  classical
  have outside:y∉punctureSide x u:=by
    intro inC
    obtain ⟨b,xb,yb⟩:=same_component_branch split ux.symm inC
    have small:Bridge x y (K∩b.cut.left):=⟨minimal.prop.1.inter b.cut.leftClosed,
      b.cut.inter_preconnected K minimal.prop.1 minimal.prop.2.1,
      ⟨minimal.prop.2.2.1,subset_closure xb⟩,⟨minimal.prop.2.2.2,subset_closure yb⟩⟩
    have eq:=minimal.eq_of_le small inter_subset_left
    have member:u∈K∩b.cut.left:=by rw [eq];exact inK
    exact b.outside member.2
  let b:=componentBranch y x u ux.symm uy.symm outside
  exact ⟨b.cut,fun h=>h (mem_connectedComponentIn ux.symm),b.outside⟩

#print axioms minimal_bridge_cut
end WellNestedWordProblem.Geometry.RayBoundary
