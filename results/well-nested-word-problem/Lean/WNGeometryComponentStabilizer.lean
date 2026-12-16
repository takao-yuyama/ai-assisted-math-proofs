import WNGeometryOrbitStep
import WNGeometryVirtualNoncrossing
import WNLocallyQuasiconvexGroup

/-! A crossing component of the orbit of a rational cut pair has
finitely generated stabilizer, and therefore has quasiconvex stabilizer
for an actual well-nested word problem. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TreeSplitting
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

theorem crossing_double_coset_reps {g:G} {p q:X} (ne:p≠q) (gi:Function.Injective (fun z:Int=>g^z))
    (gp:Shadows m (repr p) (fun n=>g^n)) (gq:Shadows m (repr q) (fun n=>g⁻¹^n))
    (cut:¬IsPreconnected ({p,q}:Set X)ᶜ) [ConnectedSpace X] [LocallyConnectedSpace X] :
    let E:=boundaryStab α ({p,q}:Set X)
    E.FG ∧ ∃D:Finset G,∀u∈crossingElements α p q,∃d∈D,∃a∈E,∃b∈E,u=a*d*b:=by
  classical
  let P:=({p,q}:Set X); let E:=boundaryStab α P
  obtain ⟨n,S,⟨x,hx,shape⟩,landing,pn,stable⟩:=invariant_component_sides m C hyp ne gi gp gq cut
  let h:=g^n
  have hi:Function.Injective (fun k:Int=>h^k):=by
    intro i j eq
    have e:g^((n:Int)*i)=g^((n:Int)*j):=by simpa only [zpow_mul,zpow_natCast] using eq
    exact (mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt pn : (n:Int)≠0)) (gi e)
  have up:Shadows m (repr p) (fun k=>h^k):=by
    obtain ⟨B,near⟩:=gp; exact ⟨B,fun k=>by simpa [h,←pow_mul] using near (n*k)⟩
  have dn:Shadows m (repr q) (fun k=>h⁻¹^k):=by
    obtain ⟨B,near⟩:=gq; exact ⟨B,fun k=>by simpa [h,inv_pow,←pow_mul] using near (n*k)⟩
  obtain ⟨hh,index⟩:=pole_stabilizer_index m C hyp hi ne up dn
  let _ : (Subgroup.zpowers (⟨h,hh⟩:E)).FiniteIndex:=index
  have efg:E.FG:=fg_of_cyclic_index E ⟨h,hh⟩
  obtain ⟨ds,_,reduce⟩:=straddling_reps m C hyp hi ne up dn S stable
  refine ⟨efg,ds.toFinset,?_⟩
  intro u cross
  have dis:Disjoint (α u '' P) P:=cross.1
  have split:q∉connectedComponentIn (α u '' P)ᶜ p:=cross.2
  have names:α u '' P={α u p,α u q}:=by simp [P]
  rw [names] at dis split
  have hits:Straddles S (α u '' P):=by
    rw [names]; exact straddles_of_crossing S hx shape dis (cross_sides dis cut landing split)
  obtain ⟨d,hd,k,match_⟩:=reduce u hits
  let s:=d⁻¹*(h^k*u)
  have sE:s∈E:=by
    change α (d⁻¹*(h^k*u)) '' P=P; rw [map_mul]
    change (fun w=>α d⁻¹ (α (h^k*u) w)) '' P=P
    rw [←image_image,show α (h^k*u) '' P=α d '' P from match_,map_inv]
    change (α d).symm '' (α d '' P)=P; rw [(α d).image_symm,(α d).preimage_image]
  refine ⟨d,List.mem_toFinset.mpr hd,(h^k)⁻¹,E.inv_mem (E.zpow_mem hh _),s,sE,?_⟩
  dsimp [s]; group

theorem component_group_fg {g:G} {p q:X} (ne:p≠q) (gi:Function.Injective (fun z:Int=>g^z))
    (gp:Shadows m (repr p) (fun n=>g^n)) (gq:Shadows m (repr q) (fun n=>g⁻¹^n))
    (cut:¬IsPreconnected ({p,q}:Set X)ᶜ) [ConnectedSpace X] [LocallyConnectedSpace X] :
    (componentGroup α p q).FG:=by
  obtain ⟨fg,D,cover⟩:=crossing_double_coset_reps m C hyp ne gi gp gq cut
  exact fg_of_double_coset_steps _ fg _ D cover

theorem grammar_component_quasiconvex
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {g:G} {p q:X} (ne:p≠q) (gi:Function.Injective (fun z:Int=>g^z))
    (gp:Shadows m (repr p) (fun n=>g^n)) (gq:Shadows m (repr q) (fun n=>g⁻¹^n))
    (cut:¬IsPreconnected ({p,q}:Set X)ᶜ) [ConnectedSpace X] [LocallyConnectedSpace X] :
    ∃Q,IsQuasiconvex m (componentGroup α p q) Q :=
  WellNestedWordProblem.Classification.locally_quasiconvex m wp (componentGroup α p q) (component_group_fg m C hyp ne gi gp gq cut)

#print axioms component_group_fg
#print axioms grammar_component_quasiconvex
end WellNestedWordProblem.Geometry.RayBoundary
