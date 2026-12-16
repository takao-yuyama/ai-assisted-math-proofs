import WellNestedWordProblem.RelativeSurfaceMaps.CoreBranching
import WellNestedWordProblem.RelativeSurfaceMaps.CoreAxisLabels
import WNGraphPairFiniteCrossingEdges
import WNGraphPairSchreierSheets
namespace WellNestedWordProblem.RelativeSurfaceMaps.AxisCore.Roots
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets
variable {B Z I:Type} [DecidableEq B] [Fintype Z] {H:Subgroup (FreeGroup B)} (R:Roots H Z I)

def DoubleVisit (v:Sheet H):Prop:=
  ∃p q:R.elevations.Visit,p≠q ∧ atSheet H (R.elevations.location p)=v ∧ atSheet H (R.elevations.location q)=v ∧
    (R.elevations.viewed p).step 0=(R.elevations.viewed q).step 0

theorem near_branch_with (N:ℕ) (pos:0<N) (period:∀i,Function.Periodic (R.elevations.line i).step (N:ℤ)) (v:Sheet H) (two:R.DoubleVisit v):
    ∃(b g:FreeGroup B),R.elevations.Branch b ∧ FreeGroup.norm g<N ∧ v=advance H g (atSheet H b):=by
  obtain ⟨p,q,diff,x,y,step⟩:=two
  let u:=R.elevations.location p
  let w:=R.elevations.location q
  let h:H:=⟨w*u⁻¹,(same H).mp (x.trans y.symm)⟩
  have shift:(h:FreeGroup B)*u=w:=by simp [h]
  obtain ⟨k,_,br⟩:=R.elevations.early_branch _ pos period p q diff h shift step
  let P:=R.elevations.viewed q
  let b:=P.at_ k.val
  let g:=b⁻¹*w
  have root:P.at_ 0=w:=by simp [P,w,Elevations.viewed,Track.location]
  have dist:=R.segment_length q 0 k.val
  have distance:FreeGroup.norm g≤k.val:=by
    rw [←FreeGroup.norm_inv_eq];simpa [g,b,root,P,Elevations.viewed,Track.location,w] using dist
  refine ⟨b,g,br,lt_of_le_of_lt distance k.isLt,?_⟩
  rw [←y,advance_at];change atSheet H w=atSheet H (b*(b⁻¹*w));rw [mul_inv_cancel_left]

theorem near_branch (v:Sheet H) (two:R.DoubleVisit v):
    ∃(b g:FreeGroup B),R.elevations.Branch b ∧ FreeGroup.norm g<R.commonLength ∧ v=advance H g (atSheet H b):=
  R.near_branch_with R.commonLength R.length_pos R.common_period v two

/-- Cardinality bound for a finite core using the actual right Schreier
action. All choices of phase and orientation are allowed in its visits. -/
theorem volume_with (N:ℕ) (pos:0<N) (period:∀i,Function.Periodic (R.elevations.line i).step (N:ℤ)) [Finite B] {V J:Type} [Finite J] (site:V→Sheet H) (inj:Function.Injective site)
    (branch:J→Sheet H) (double:∀v,R.DoubleVisit (site v))
    (cover:∀x,R.elevations.Branch x→∃j,branch j=atSheet H x):
    Nat.card V≤Nat.card J*Nat.card {g:FreeGroup B // FreeGroup.norm g≤N}:=by
  classical
  let Ball:={g:FreeGroup B // FreeGroup.norm g≤N}
  let _ :Finite Ball:=(BoundaryCut.norm_ball _).to_subtype
  have rep (v:V):∃p:J×Ball,site v=advance H p.2.val (branch p.1):=by
    obtain ⟨x,g,br,small,eq⟩:=R.near_branch_with N pos period _ (double v)
    obtain ⟨j,jj⟩:=cover x br
    exact ⟨(j,⟨g,small.le⟩),jj ▸ eq⟩
  choose f good using rep
  have unique:Function.Injective f:=by
    intro u v eq
    apply inj
    rw [good u,good v,eq]
  exact (Nat.card_le_card_of_injective f unique).trans (by rw [Nat.card_prod])
theorem volume [Finite B] {V J:Type} [Finite J] (site:V→Sheet H) (inj:Function.Injective site)
    (branch:J→Sheet H) (double:∀v,R.DoubleVisit (site v))
    (cover:∀x,R.elevations.Branch x→∃j,branch j=atSheet H x):
    Nat.card V≤Nat.card J*Nat.card {g:FreeGroup B // FreeGroup.norm g≤R.commonLength}:=
  R.volume_with R.commonLength R.length_pos R.common_period site inj branch double cover
#print axioms volume
end WellNestedWordProblem.RelativeSurfaceMaps.AxisCore.Roots
