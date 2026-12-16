import WNGeometryTwoSeam
import WNGeometrySingletonCuts
import WNGeometryPeriodicPoles

/-! Two closed halves attached along the poles of a cyclic group are
connected on both sides if each half is invariant and has an interior
point distinct from the poles. Thus no global singleton cut separates
the poles of such a wall. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

private theorem fixed_closed_piece (f:X≃ₜX) {D E:Set X} {r:X} (dc:IsClosed D) (ec:IsClosed E)
    (dis:Disjoint D E) (conn:IsPreconnected D) (rd:r∈D) (fixed:f r=r) (cover:f '' D⊆D∪E):f '' D⊆D:=by
  have con:=conn.image f f.continuous.continuousOn
  have no:(f '' D)∩(D∩E)=∅:=by rw [Set.disjoint_iff_inter_eq_empty.mp dis,inter_empty]
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp con D E dc ec cover no).resolve_right
    (fun miss=>Set.disjoint_left.mp dis rd (miss (fixed ▸ mem_image_of_mem f rd)))

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

private theorem closed_power_limit {h:G} {r s:Y} (hi:Function.Injective (fun z:ℤ=>h^z))
    (hp:Shadows m (repr r) (fun n=>h^n)) (hn:Shadows m (repr s) (fun n=>h⁻¹^n))
    (D:Set Y) (cl:IsClosed D) {x:Y} (hx:x∈D) (xs:x≠s) (invar:β h '' D⊆D):r∈D:=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  by_contra missing
  obtain ⟨N,bound⟩:=north_south m C hyp r s hi hp hn Dᶜ {x}ᶜ cl.isOpen_compl missing isClosed_singleton.isOpen_compl xs.symm
  have stays (n:Nat):β (h^n) x∈D:=by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ',map_mul,Homeomorph.mul_apply];exact invar (mem_image_of_mem _ ih)
  exact bound N le_rfl x (fun t=>t rfl) (stays N)

theorem connected_periodic_side [ConnectedSpace Y] {h:G} {r s:Y} (hi:Function.Injective (fun z:ℤ=>h^z))
    (hp:Shadows m (repr r) (fun n=>h^n)) (hn:Shadows m (repr s) (fun n=>h⁻¹^n))
    (R L:Set Y) (rc:IsClosed R) (lc:IsClosed L) (all:R∪L=univ) (seam:R∩L={r,s})
    (stab:∀x,β h x∈R ↔ x∈R) (extra:(R\{r,s}).Nonempty):IsPreconnected R:=by
  by_contra disconnected
  obtain ⟨D,E,dc,ec,dis,de,rd,se,dcon,econ⟩:=two_seam_decomposition R L r s rc lc all seam disconnected
  have rev:Function.Injective (fun z:ℤ=>h⁻¹^z):=by intro a b eq;exact hi (by simpa using eq)
  have hp':Shadows m (repr r) (fun n=>(h⁻¹)⁻¹^n):=by simpa only [inv_inv] using hp
  have fr:β h r=r:=(fixes_power_iff m C hyp hi hp h).mpr ⟨1,by decide,by simp⟩
  have fs:β h⁻¹ s=s:=(fixes_power_iff m C hyp rev hn h⁻¹).mpr ⟨1,by decide,by simp⟩
  have inv {k:G} {p:Y} (fix:β k p=p):β k⁻¹ p=p:=by
    rw [map_inv,Homeomorph.inv_apply];exact (β k).symm_apply_eq.mpr fix.symm
  have ir:β h⁻¹ r=r:=inv fr
  have hs:β h s=s:=by simpa using inv fs
  have backward:β h⁻¹ '' D⊆D:=by
    apply fixed_closed_piece (β h⁻¹) dc ec dis dcon rd ir
    rintro z ⟨x,xd,rfl⟩;rw [de];apply (stab _).mp
    rw [map_inv,Homeomorph.inv_apply,Homeomorph.apply_symm_apply];exact de ▸ Or.inl xd
  have forward:β h '' E⊆E:=by
    apply fixed_closed_piece (β h) ec dc dis.symm econ se hs
    rintro z ⟨x,xe,rfl⟩;rw [union_comm,de];apply (stab _).mpr;exact de ▸ Or.inr xe
  obtain ⟨x,xr,away⟩:=extra
  rcases (show x∈D∪E from de ▸ xr) with xd|xe
  · have atS:=closed_power_limit m C hyp rev hn hp' D dc xd (fun eq=>away (Or.inl eq)) backward
    exact Set.disjoint_left.mp dis atS se
  · have atR:=closed_power_limit m C hyp hi hp hn E ec xe (fun eq=>away (Or.inr eq)) forward
    exact Set.disjoint_left.mp dis rd atR

theorem singleton_preserves_periodic_pair [ConnectedSpace Y] {h:G} {r s:Y}
    (hi:Function.Injective (fun z:ℤ=>h^z)) (hp:Shadows m (repr r) (fun n=>h^n))
    (hn:Shadows m (repr s) (fun n=>h⁻¹^n)) (S:BoundarySides r s)
    (left:∀x,β h x∈S.left ↔ x∈S.left) (p:Y) (A:SingletonCut p):
    ¬(r∈A.rightᶜ ∧ s∈A.leftᶜ):=by
  let R:=S.rightᶜ;let L:=S.leftᶜ
  have all:R∪L=univ:=by rw [←compl_inter,Set.disjoint_iff_inter_eq_empty.mp S.disjoint.symm,compl_empty]
  have seam:R∩L={r,s}:=by rw [←compl_union,union_comm,S.cover,compl_compl]
  have extraR:(R\{r,s}).Nonempty:=by
    obtain ⟨x,xl⟩:=S.leftNonempty
    exact ⟨x,Set.disjoint_left.mp S.disjoint xl,(show x∈({r,s}:Set Y)ᶜ from S.cover ▸ (show x∈S.left∪S.right from Or.inl xl))⟩
  have extraL:(L\{r,s}).Nonempty:=by
    obtain ⟨x,xl⟩:=S.rightNonempty
    exact ⟨x,Set.disjoint_left.mp S.disjoint.symm xl,(show x∈({r,s}:Set Y)ᶜ from S.cover ▸ (show x∈S.left∪S.right from Or.inr xl))⟩
  have fr:β h r=r:=(fixes_power_iff m C hyp hi hp h).mpr ⟨1,by decide,by simp⟩
  have rev:Function.Injective (fun z:ℤ=>h⁻¹^z):=by intro a b e;exact hi (by simpa using e)
  have fs:β h s=s:=by
    have f:β h⁻¹ s=s:=(fixes_power_iff m C hyp rev hn h⁻¹).mpr ⟨1,by decide,by simp⟩
    rw [map_inv,Homeomorph.inv_apply] at f;exact (congrArg (β h) f).symm.trans ((β h).apply_symm_apply _)
  have fixed (x:Y):β h x∈({r,s}:Set Y) ↔ x∈({r,s}:Set Y):=by
    change (β h x=r ∨ β h x=s) ↔ (x=r ∨ x=s)
    have atPoint (z:Y) (fix:β h z=z):β h x=z ↔ x=z:=
      ⟨fun e=>(β h).injective (e.trans fix.symm),fun e=>e ▸ fix⟩
    exact or_congr (atPoint r fr) (atPoint s fs)
  have alt:R=S.left∪{r,s}:=by
    ext x;change x∉S.right ↔ _
    by_cases poles:x∈({r,s}:Set Y)
    · have none:x∉S.left∪S.right:=fun hit=>(S.cover ▸ hit) poles
      exact ⟨fun _=>Or.inr poles,fun _ hit=>none (Or.inr hit)⟩
    · have inU:x∈S.left∪S.right:=S.cover ▸ poles
      exact ⟨fun n=>Or.inl (inU.resolve_right n),fun a=>Set.disjoint_left.mp S.disjoint (a.resolve_right poles)⟩
  have rcon:=connected_periodic_side m C hyp hi hp hn R L S.openRight.isClosed_compl S.openLeft.isClosed_compl all seam
    (by intro x;rw [alt];exact or_congr (left x) (fixed x)) extraR
  have lcon:=connected_periodic_side m C hyp hi hp hn L R S.openLeft.isClosed_compl S.openRight.isClosed_compl
    ((union_comm ..).trans all) ((inter_comm ..).trans seam) (fun x=>not_congr (left x)) extraL
  rintro ⟨apartR,apartS⟩
  have safe:p≠r ∧ p≠s:=by
    have ap:p∈A.left∩A.right:=A.seam ▸ mem_singleton p
    exact ⟨fun e=>apartR (e ▸ ap.2),fun e=>apartS (e ▸ ap.1)⟩
  have useSide (K:Set Y) (connected:IsPreconnected K) (no:p∉K) (rr:r∈K) (ss:s∈K):False:=by
    have dis:K∩(A.left∩A.right)=∅:=by rw [A.seam];exact eq_empty_iff_forall_notMem.mpr (fun x hx=>no ((show x=p from hx.2) ▸ hx.1))
    have choice:=isPreconnected_iff_subset_of_disjoint_closed.mp connected A.left A.right A.leftClosed A.rightClosed
      (A.cover ▸ subset_univ K) dis
    exact choice.elim (fun e=>apartS (e ss)) (fun e=>apartR (e rr))
  have pin:p∉R∩L:=by rw [seam];exact fun e=>e.elim safe.1 safe.2
  have rr:r∈R∩L:=seam ▸ (by simp : r∈({r,s}:Set Y))
  have ss:s∈R∩L:=seam ▸ (by simp : s∈({r,s}:Set Y))
  by_cases pr:p∈R
  · exact useSide L lcon (fun pl=>pin ⟨pr,pl⟩) rr.2 ss.2
  · exact useSide R rcon pr rr.1 ss.1

#print axioms connected_periodic_side
#print axioms singleton_preserves_periodic_pair
end WellNestedWordProblem.Geometry.RayBoundary
