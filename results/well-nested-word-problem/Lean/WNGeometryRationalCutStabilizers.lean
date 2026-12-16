import WNGeometryRationalCutDendron
import WNGeometryFiberedirections

/-! A cut point with a singleton fibre has finite stabilizer in the
rational quotient; for an arbitrary cut point, fixing any second
distinct point gives finite intersection. Infinite cut stabilizers
occur in only finitely many orbits controlled by the grammar. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem small_cut_fiber_finite {Z:Type} [TopologicalSpace Z] [T2Space Z] [LocallyConnectedSpace Z]
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1}) (α:G→*Z≃ₜZ)
    (q:Y→Z) (cont:Continuous q) (onto:Function.Surjective q) (equiv:∀g x,q (β g x)=α g (q x))
    (z:Z) (cut:¬IsPreconnected ({z}:Set Z)ᶜ) (small:(q ⁻¹' {z}).Subsingleton):Finite (fiberStabilizer α z):=by
  obtain ⟨x,hx⟩:=onto z
  apply finite_periodic_subgroup m C hyp wp
  intro h hH
  by_contra nt
  have hi:Function.Injective (fun i:ℤ=>h^i):=injective_zpow_iff_not_isOfFinOrder.mpr nt
  obtain ⟨r,s,rs,hp,hn⟩:=exists_power_poles m C hyp wp h hi
  have fx:β h x=x:=small (show q (β h x)=z from (equiv _ _).trans (hx ▸ hH)) hx
  have pole:x=r ∨ x=s:=CyclicWallTree.fixed_power_poles m C hyp hi hp hn 1 one_pos x (by simpa using fx)
  rcases pole with eq|eq
  · have rz:q r=z:=eq ▸ hx
    have sq:=quotient_cut_pairs m C hyp α q cont onto equiv hi hp hn (rz ▸ cut)
    exact rs (small rz (sq.trans rz))
  · have sz:q s=z:=eq ▸ hx
    have rev:Function.Injective (fun i:ℤ=>h⁻¹^i):=by intro i j e;exact hi (by simpa using e)
    have rq:=quotient_cut_pairs m C hyp α q cont onto equiv rev hn (by simpa only [inv_inv] using hp) (sz ▸ cut)
    exact rs (small (rq.trans sz) sz)

variable [conn:ConnectedSpace (Boundary (wordDistance m) (1:G))]
include C hyp conn
local notation "π" => (@rationalProjection Y _ _)
local notation "γ" => rationalAction β

theorem rational_cut_pair_finite (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (z w:RationalQuot Y) (cut:¬IsPreconnected ({z}:Set _)ᶜ) (apart:z≠w):
    Finite (fiberStabilizer γ z⊓fiberStabilizer γ w:Subgroup G):=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  let _ : T2Space (RationalQuot Y):=rational_quotient_hausdorff
  let _ : LocallyConnectedSpace (RationalQuot Y):=rational_quotient_locally_connected
  by_cases size:(π ⁻¹' {z}).Nontrivial
  · exact finite_fiber_intersection m C hyp γ π continuous_quotient_mk' (fun _ _=>rfl) wp Quotient.mk_surjective apart size _ (fun _ h=>h)
  · let _ : Finite (fiberStabilizer γ z):=small_cut_fiber_finite m C hyp wp γ π continuous_quotient_mk'
      Quotient.mk_surjective (fun _ _=>rfl) z cut (not_nontrivial_iff.mp size)
    exact Finite.of_injective (Subgroup.inclusion (inf_le_left (a:=fiberStabilizer γ z) (b:=fiberStabilizer γ w)))
      (Subgroup.inclusion_injective _)

theorem rational_infinite_cut_orbits (P:Presentation A) (sound:SoundReps A P) (big:Powers.BigPowers A.gen)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K):
    ∃r:J→Y,(∀j,Shadows m (repr (r j)) (fun n=>(A.gen (A.base j))^n)) ∧
      ∀z:RationalQuot Y,¬IsPreconnected ({z}:Set _)ᶜ → ¬Finite (fiberStabilizer γ z) →
      ∃j∈P.tags,∃g:G,γ g (π (r j))=z:=by
  classical
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  let _ : T2Space (RationalQuot Y):=rational_quotient_hausdorff
  let _ : LocallyConnectedSpace (RationalQuot Y):=rational_quotient_locally_connected
  obtain ⟨r,hp,cover⟩:=finite_orbits_of_connected_fibers m C hyp P sound big wp law γ π continuous_quotient_mk' (fun _ _=>rfl)
  refine ⟨r,hp,?_⟩
  intro z cut inf
  obtain ⟨x,rfl⟩:=Quotient.exists_rep z
  apply cover
  · change IsConnected (π ⁻¹' {π x});rw [rational_fiber];exact rational_class_connected x
  · by_contra small
    exact inf (small_cut_fiber_finite m C hyp wp γ π continuous_quotient_mk' Quotient.mk_surjective (fun _ _=>rfl)
      _ cut (not_nontrivial_iff.mp small))

#print axioms rational_cut_pair_finite
#print axioms rational_infinite_cut_orbits
end WellNestedWordProblem.Geometry.RayBoundary
