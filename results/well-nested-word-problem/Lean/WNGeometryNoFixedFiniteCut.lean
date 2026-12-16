import WNGeometryCutFibers
import WNGeometryDenseBoundaryOrbit

/-! There is no global fixed class in the finite-separator quotient.
In fact each boundary point is separated from one of its generator
translates by infinitely many distinct singleton cut points. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} [Infinite G]
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem dense_orbit_of_global_cut (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (p : Y)
    (cut : ¬ IsPreconnected ({p} : Set Y)ᶜ) (x : Y) : Dense (range (fun g : G => β g x)) := by
  let _ : T2Space Y := hausdorff_boundary m C hyp
  obtain ⟨A⟩ := exists_singleton_cut p cut
  obtain ⟨v, vu⟩ := A.leftOnly
  obtain ⟨w, ww⟩ := A.rightOnly
  have pp : p ∈ A.left ∩ A.right := A.seam ▸ mem_singleton _
  have vi : v ∈ A.left := A.closed_half ▸ Or.inr vu
  let t : Triple Y := ⟨p, v, w, fun eq => vu (eq ▸ pp.2),
    fun eq => ww (eq ▸ pp.1), fun eq => ww (eq ▸ vi)⟩
  obtain ⟨B, h, hi, r, s, br, bs, hp, hn⟩ := global_cut_separates_poles m C hyp ends wp tf p cut t
  have bp : p ∈ B.left ∩ B.right := B.seam ▸ mem_singleton _
  have out : p ∉ ({r, s} : Set Y) := fun e => e.elim (fun eq => br (eq ▸ bp.2)) (fun eq => bs (eq ▸ bp.1))
  have dist : r ≠ s := fun eq => bs (eq ▸ (B.closed_half ▸ (show r ∈ insert p B.rightᶜ from Or.inr br)))
  exact dense_orbit_of_axis m C hyp hi dist hp hn p out x

theorem generator_infinite_separators (endG:OneEnded ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ) (x:Y):
    ∃s:T,(singletonSeparators x (β (ev s) x)).Infinite:=by
  classical
  let _ : ConnectedSpace Y:=connected_boundary m C hyp endG
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  obtain ⟨A,_,_,wander⟩:=global_cut_wandering_wall m C hyp wp tf p cut
  obtain ⟨w,ww⟩:=A.rightOnly
  obtain ⟨v,vu⟩:=A.leftOnly
  have vi:v∈A.left:=A.closed_half ▸ Or.inr vu
  have wi:w∈A.right:=(show w∈A.left∪A.right from A.cover ▸ mem_univ _).resolve_left ww
  let f:=fun g:G=>β g x
  let V:=f ⁻¹' A.rightᶜ
  have dense:Dense (range f):=dense_orbit_of_global_cut m C hyp endG wp tf p cut x
  have vbig:V.Infinite:=dense_open_visits f dense _ A.rightClosed.isOpen_compl A.leftOnly (fun all=>(all ▸ mem_univ w) wi)
  have alt:=(dense_open_visits f dense _ A.leftClosed.isOpen_compl A.rightOnly (fun all=>(all ▸ mem_univ v) vi))
  have ubig:Vᶜ.Infinite:=alt.mono (by
    intro z hz out
    exact hz (A.closed_half ▸ (show f z∈insert p A.rightᶜ from Or.inr out)))
  obtain ⟨a,many⟩:=generator_discrepancies m endG V vbig ubig
  refine ⟨a,fun finite=>many ((finitely_many_cut_flips β A wander x (β (ev a) x) finite).subset ?_)⟩
  intro g diff
  change ¬(β g x∈A.rightᶜ ↔ β g (β (ev a) x)∈A.rightᶜ)
  change ¬(β g x∈A.rightᶜ ↔ β (g*ev a) x∈A.rightᶜ) at diff
  rwa [map_mul,Homeomorph.mul_apply] at diff

theorem no_fixed_finite_cut (endG:OneEnded ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ) (z:Quotient (finiteCutSetoid Y)):
    ∃s:T,finiteCutMap (β (ev s)) z≠z:=by
  induction z using Quotient.inductionOn with
  | _ x =>
    obtain ⟨s,big⟩:=generator_infinite_separators m C hyp endG wp tf p cut x
    exact ⟨s,fun eq=>big (Quotient.exact eq.symm)⟩

#print axioms dense_orbit_of_global_cut
#print axioms no_fixed_finite_cut
end WellNestedWordProblem.Geometry.RayBoundary
