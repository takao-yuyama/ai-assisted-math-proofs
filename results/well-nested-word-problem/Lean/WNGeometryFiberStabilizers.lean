import WNGeometryQuotientCutAxes

/-! The full stabilizers of distinct fibres of an equivariant quotient
have finite intersection whenever one fibre is nondegenerate. This
does not require local connectedness of the quotient, nor finite
generation of either stabilizer. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp
variable {Z:Type} [TopologicalSpace Z] [T1Space Z]
variable (α:G→*Z≃ₜZ) (q:Boundary (wordDistance m) (1:G)→Z) (cont:Continuous q)
  (equiv:∀g x,q (boundaryAction m C hyp g x)=α g (q x))

include C hyp cont equiv

private theorem forward_fibre {h:G} {r s:Y} (hi:Function.Injective (fun z:ℤ=>h^z))
    (hp:Shadows m (repr r) (fun n=>h^n)) (hn:Shadows m (repr s) (fun n=>h⁻¹^n))
    {z:Z} (fix:α h z=z) {x:Y} (inF:q x=z) (other:x≠s):q r=z:=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  by_contra out
  obtain ⟨N,turn⟩:=north_south m C hyp r s hi hp hn (q ⁻¹' ({z}:Set Z)ᶜ) {x}ᶜ
    (isClosed_singleton.isOpen_compl.preimage cont) out isClosed_singleton.isOpen_compl other.symm
  have fixed (n:Nat):α (h^n) z=z:=by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',map_mul,Homeomorph.mul_apply,ih,fix]
  exact turn N le_rfl x (fun bad=>bad rfl) (show q (β (h^N) x)=z from (equiv _ _).trans (inF ▸ fixed N))

theorem nondegenerate_fixed_fiber {h:G} {r s:Y} (hi:Function.Injective (fun z:ℤ=>h^z))
    (hp:Shadows m (repr r) (fun n=>h^n)) (hn:Shadows m (repr s) (fun n=>h⁻¹^n))
    {z:Z} (fix:α h z=z) (large:(q ⁻¹' {z}).Nontrivial):q r=z ∧ q s=z:=by
  obtain ⟨x,hx,y,hy,ne⟩:=large
  have get (v:Y):∃u:Y,q u=z ∧ u≠v:=by
    by_cases eq:x=v
    · exact ⟨y,hy,fun same=>ne (eq.trans same.symm)⟩
    · exact ⟨x,hx,eq⟩
  obtain ⟨u,uz,us⟩:=get s
  obtain ⟨v,vz,vr⟩:=get r
  have rev:Function.Injective (fun k:ℤ=>h⁻¹^k):=by intro a b e;exact hi (by simpa using e)
  have ifix:α h⁻¹ z=z:=by rw [map_inv,Homeomorph.inv_apply];exact (α h).symm_apply_eq.mpr fix.symm
  exact ⟨forward_fibre m C hyp α q cont equiv hi hp hn fix uz us,
    forward_fibre m C hyp α q cont equiv rev hn (by simpa only [inv_inv] using hp) ifix vz vr⟩

theorem two_fixed_fibers_torsion (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (onto:Function.Surjective q) {z w:Z} (ne:z≠w) (large:(q ⁻¹' {z}).Nontrivial)
    {h:G} (fixedZ:α h z=z) (fixedW:α h w=w):IsOfFinOrder h:=by
  by_contra nt
  have hi:Function.Injective (fun k:ℤ=>h^k):=injective_zpow_iff_not_isOfFinOrder.mpr nt
  obtain ⟨r,s,_,hp,hn⟩:=exists_power_poles m C hyp wp h hi
  obtain ⟨rz,sz⟩:=nondegenerate_fixed_fiber m C hyp α q cont equiv hi hp hn fixedZ large
  obtain ⟨u,uw⟩:=onto w
  have us:u≠s:=fun eq=>ne (sz.symm.trans (eq ▸ uw))
  exact ne (rz.symm.trans (forward_fibre m C hyp α q cont equiv hi hp hn fixedW uw us))

theorem finite_fiber_intersection (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (onto:Function.Surjective q) {z w:Z} (ne:z≠w) (large:(q ⁻¹' {z}).Nontrivial)
    (H:Subgroup G) (fixed:∀h∈H,α h z=z ∧ α h w=w):Finite H:=by
  apply finite_periodic_subgroup m C hyp wp H
  intro h hh
  exact two_fixed_fibers_torsion m C hyp α q cont equiv wp onto ne large (fixed h hh).1 (fixed h hh).2

theorem fiber_malnormal (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (tf:∀g:G,IsOfFinOrder g → g=1) (onto:Function.Surjective q) {z:Z} (large:(q ⁻¹' {z}).Nontrivial)
    {g h:G} (outside:α g z≠z) (first:α h z=z) (second:α (g⁻¹*h*g) z=z):h=1:=by
  have e:α h (α g z)=α g z:=by
    have eq:=congrArg (α g) second
    simpa only [map_mul,Homeomorph.mul_apply,map_inv,Homeomorph.inv_apply,Homeomorph.apply_symm_apply] using eq
  exact tf h (two_fixed_fibers_torsion m C hyp α q cont equiv wp onto outside.symm large first e)

#print axioms finite_fiber_intersection
#print axioms fiber_malnormal
end WellNestedWordProblem.Geometry.RayBoundary
