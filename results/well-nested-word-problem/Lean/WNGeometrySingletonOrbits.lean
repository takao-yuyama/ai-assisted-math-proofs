import WNGeometrySingletonCuts
import WNGeometryPointStabilizers

/-! At a singleton cut with trivial point stabilizer, all the
translates of either open side are compatible. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X F:Type} [TopologicalSpace X] [Group F]

def SingletonCut.map {z:X} (A:SingletonCut z) (f:X≃ₜX):SingletonCut (f z) where
  left:=f '' A.left
  right:=f '' A.right
  leftClosed:=f.isClosedMap _ A.leftClosed
  rightClosed:=f.isClosedMap _ A.rightClosed
  cover:=by rw [←image_union,A.cover,Set.image_univ,f.surjective.range_eq]
  seam:=by rw [←Set.image_inter f.injective,A.seam,image_singleton]
  leftOnly:=by rw [←f.image_compl];exact A.leftOnly.image _
  rightOnly:=by rw [←f.image_compl];exact A.rightOnly.image _

theorem translates_compatible_of_stable [ConnectedSpace X] (α:F→*X≃ₜX) {z:X} (A:SingletonCut z)
    (stable:∀g:F,α g z=z → Compatible A.rightᶜ (α g '' A.rightᶜ)):
    ∀g:F,Compatible A.rightᶜ (α g '' A.rightᶜ):=by
  intro g
  by_cases fix:α g z=z
  · exact stable g fix
  · have h:=A.compatible (A.map (α g)) (Ne.symm fix)
    rwa [show (A.map (α g)).right=α g '' A.right from rfl,←(α g).image_compl] at h

theorem compatible_of_free_cut [ConnectedSpace X] (α:F→*X≃ₜX) {z:X} (A:SingletonCut z)
    (free:∀g:F,α g z=z → g=1):∀g:F,Compatible A.rightᶜ (α g '' A.rightᶜ):=by
  apply translates_compatible_of_stable α A
  intro g fixed;rw [free g fixed,map_one]
  exact Or.inr (Or.inl (by change A.rightᶜ ⊆ id '' A.rightᶜ;rw [image_id]))

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T → G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem free_or_pole (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) (p:Y):
    (∀g:G,β g p=p → g=1) ∨ ∃g:G,Function.Injective (fun z:Int=>g^z) ∧ ∃q:Y,p≠q ∧
      Shadows m (repr p) (fun n=>g^n) ∧ Shadows m (repr q) (fun n=>g⁻¹^n) ∧
      ∀d:G,β d p=p → ∃k:Int,g^k=d:=by
  classical
  let H:=boundaryStab β ({p}:Set Y)
  have mem (d:G):d∈H ↔ β d p=p:=by change β d '' ({p}:Set Y)={p} ↔ _;simp
  have vc:Group.IsVirtuallyCyclic H:=point_stabilizer_elementary m C hyp wp H p (fun g t=>(mem g).mp t)
  let _ : Group.IsVirtuallyCyclic H:=vc
  have cyc:IsCyclic H:=CyclicStabilizers.torsionfree_cyclic (fun x tor=>by
    apply Subtype.ext;apply tf;obtain ⟨n,hn,e⟩:=tor.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val e⟩)
  obtain ⟨v,gen⟩:=isCyclic_iff_exists_zpowers_eq_top.mp cyc
  let c:G:=v.val
  have spans (d:G) (fix:β d p=p):∃k:Int,c^k=d:=by
    let u:H:=⟨d,(mem _).mpr fix⟩
    have hit:u∈Subgroup.zpowers v:=gen ▸ Subgroup.mem_top u
    obtain ⟨k,e⟩:=Subgroup.mem_zpowers_iff.mp hit
    exact ⟨k,congrArg Subtype.val e⟩
  by_cases e:c=1
  · left;intro d f;obtain ⟨k,h⟩:=spans d f;simpa [e] using h.symm
  have ci:Function.Injective (fun z:Int=>c^z):=injective_zpow_iff_not_isOfFinOrder.mpr (fun tor=>e (tf c tor))
  obtain ⟨a,b,ab,pos,neg⟩:=exists_power_poles m C hyp wp c ci
  have keep:β c p=p:=(mem _).mp v.property
  have which:p=a ∨ p=b:=CyclicWallTree.fixed_power_poles m C hyp ci pos neg 1 one_pos p (by simpa using keep)
  rcases which with rfl|rfl
  · exact Or.inr ⟨c,ci,b,ab,pos,neg,spans⟩
  · have ii:Function.Injective (fun z:Int=>c⁻¹^z):=by intro i j eq;exact ci (by simpa using eq)
    refine Or.inr ⟨c⁻¹,ii,a,ab.symm,neg,by simpa only [inv_inv] using pos,?_⟩
    intro d fix;obtain ⟨k,eq⟩:=spans d fix
    exact ⟨-k,by simpa using eq⟩

#print axioms free_or_pole
end WellNestedWordProblem.Geometry.RayBoundary
