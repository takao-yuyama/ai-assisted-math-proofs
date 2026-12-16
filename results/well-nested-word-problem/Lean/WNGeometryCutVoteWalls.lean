import WNGeometryGlobalCutWalls
import WNGeometryVoteDiscrepancy

/-! A global boundary cut forces an infinite interval of nested group
halfspaces over a single Cayley edge. The halfspaces are distinct actual
subsets of the group, even when the cut point itself is periodic. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X] [ConnectedSpace X]

theorem SingletonCut.closure_side {p:X} (A:SingletonCut p):closure A.rightᶜ=A.left:=by
  apply Subset.antisymm
  · apply closure_minimal _ A.leftClosed
    rw [←A.closed_half];exact subset_insert ..
  · rw [←A.closed_half]
    apply insert_subset _ subset_closure
    exact frontier_subset_closure (A.front ▸ mem_singleton _)

theorem SingletonCut.regular_side {p:X} (A:SingletonCut p):interior (closure A.rightᶜ)=A.rightᶜ:=by
  rw [A.closure_side,interior_eq_compl_closure_compl]
  exact congrArg compl A.swap.closure_side

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp
local notation "M" => majoritySet m C hyp

theorem majority_reflects_inclusion (unb:Unbounded m) (t:Triple Y) (U V:Set Y)
    (uo:IsOpen U) (vr:interior (closure V)=V) (votes:M t U⊆M t V):U⊆V:=by
  rw [←vr];apply uo.subset_interior_iff.mpr
  intro x xu;by_contra xv
  let O:=U∩(closure V)ᶜ
  have op:IsOpen O:=uo.inter isClosed_closure.isOpen_compl
  obtain ⟨N,inside⟩:=ray_votes m C hyp unb t x O op ⟨xu,xv⟩
  let g:=(repr x).pt N
  have yes:t.two (fun w=>β g w∈O):=inside N le_rfl
  have left:g∈M t U:=t.mono (fun w (h:β g w∈O)=>h.1) yes
  have right:g∈M t V:=votes left
  exact (t.not_two (fun w=>β g w∈V)).mpr (t.mono (fun w (h:β g w∈O)=>fun hit=>h.2 (subset_closure hit)) yes) right

private theorem shifting (V:Set G) (d:G):
    (fun z:G=>d⁻¹*z) '' V=(fun z:G=>d*z) ⁻¹' V:=by
  ext z; constructor
  · rintro ⟨v,hv,rfl⟩;change d*(d⁻¹*v)∈V;simpa using hv
  · intro hz;exact ⟨d*z,hz,by simp⟩

theorem interval_from_wall [Infinite G] (endG:OneEnded ev) (p:Y) (A:SingletonCut p)
    (nested:∀d:G,Compatible A.rightᶜ (β d '' A.rightᶜ))
    (free:∀d:G,β d '' A.rightᶜ=A.rightᶜ → d=1) (t:Triple Y):
    let V:=M t A.rightᶜ
      let f:=fun d:G=>(fun z:G=>d*z) ⁻¹' V
      Function.Injective f ∧ (∀d:G,Compatible V (f d)) ∧
      ∃s:T,{S:Set G | S∈range f ∧ ¬((1:G)∈S ↔ ev s∈S)}.Infinite:=by
  let _ : ConnectedSpace Y:=connected_boundary m C hyp endG
  have unb:=unbounded_of_infinite m
  let U:=A.rightᶜ
  let V:=M t U
  let f:=fun d:G=>(fun z:G=>d*z) ⁻¹' V
  have eq (d:G):M t (β d⁻¹ '' U)=f d:=(majority_translate m C hyp t U d⁻¹).trans (shifting V d)
  have reg (d:G):interior (closure (β d '' U))=β d '' U:=by
    rw [←(β d).image_closure,←(β d).image_interior,A.regular_side]
  have op (d:G):IsOpen (β d '' U):=(β d).isOpenMap _ A.rightClosed.isOpen_compl
  have inj:Function.Injective f:=by
    intro x y e
    rw [←eq x,←eq y] at e
    have same:β x⁻¹ '' U=β y⁻¹ '' U:=
      Subset.antisymm (majority_reflects_inclusion m C hyp unb t _ _ (op _) (reg _) e.subset)
        (majority_reflects_inclusion m C hyp unb t _ _ (op _) (reg _) e.symm.subset)
    have fixes:β (y*x⁻¹) '' U=U:=by
      calc
        β (y*x⁻¹) '' U = β y '' (β x⁻¹ '' U) := by rw [image_image,map_mul];rfl
        _ = β y '' (β y⁻¹ '' U) := congrArg (fun S=>β y '' S) same
        _ = U := by rw [map_inv];exact (β y).image_symm_image U
    have full:=free (y*x⁻¹) fixes
    exact (mul_inv_eq_one.mp full).symm
  refine ⟨inj,?_,?_⟩
  · intro d;change Compatible V (f d);rw [←eq d]
    exact t.compatible (fun h:G=>β h) (nested d⁻¹)
  · obtain ⟨x,xu⟩:=A.leftOnly
    obtain ⟨y,yv⟩:=A.rightOnly
    have vbig:=open_majority_infinite m C hyp unb t x U A.rightClosed.isOpen_compl xu
    have wbig:=open_majority_infinite m C hyp unb t y A.leftᶜ A.leftClosed.isOpen_compl yv
    have other:Vᶜ.Infinite:=wbig.mono (by
      intro k hk;change ¬t.two (fun w=>β k w∈U)
      apply (t.not_two _).mpr
      apply t.mono _ (show t.two (fun w=>β k w∈A.leftᶜ) from hk)
      intro w outside inside
      exact outside ((show U⊆A.left from A.closed_half ▸ subset_insert ..) inside))
    obtain ⟨s,seams⟩:=generator_discrepancies m endG V vbig other
    refine ⟨s,(seams.image (Function.Injective.injOn inj)).mono ?_⟩
    rintro _ ⟨z,zd,rfl⟩
    refine ⟨mem_range_self z,?_⟩
    change ¬(z*1∈V ↔ z*ev s∈V)
    simpa using zd

theorem global_cut_infinite_interval [Infinite G] (endG:OneEnded ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ) (t:Triple Y):
    ∃A:SingletonCut p,let V:=M t A.rightᶜ
      let f:=fun d:G=>(fun z:G=>d*z) ⁻¹' V
      Function.Injective f ∧ (∀d:G,Compatible V (f d)) ∧
      ∃s:T,{S:Set G | S∈range f ∧ ¬((1:G)∈S ↔ ev s∈S)}.Infinite:=by
  let _ : ConnectedSpace Y:=connected_boundary m C hyp endG
  obtain ⟨A,nested,free⟩:=global_cut_free_wall m C hyp wp tf p cut
  exact ⟨A,interval_from_wall m C hyp endG p A nested free t⟩

#print axioms global_cut_infinite_interval
end WellNestedWordProblem.Geometry.RayBoundary
