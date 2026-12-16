import WNGeometryCyclicSeams
import WNGeometryPointStabilizers
import WNGeometryBoundaryAxis
import WNGeometryCountableComponents

/-! In an equivariant locally connected quotient of the ordinary
boundary, a cut point cannot have only one of a loxodromic pair in
its fibre. The conclusion uses the north-south dynamics on the source,
without any local connectedness hypothesis on the source. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Topology
theorem poles_dense_in_continuum {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (D F:Set X) (sep:IsTotallyDisconnected Dᶜ) (closed:IsClosed F) (conn:IsConnected F) (non:F.Nontrivial):
    Dense ((Subtype.val:F→X) ⁻¹' D):=by
  let _ : CompactSpace F:=isCompact_iff_compactSpace.mp closed.isCompact
  let _ : ConnectedSpace F:=isConnected_iff_connectedSpace.mp conn
  let _ : Nontrivial F:=non.coe_sort
  apply dense_iff_inter_open.mpr
  rintro O op ⟨x,xo⟩
  obtain ⟨K,_,kc,_,within,size⟩:=open_component_has_continuum O op x xo
  by_contra! empty
  have avoid:(Subtype.val:F→X) '' K⊆Dᶜ:=by
    rintro y ⟨z,kz,rfl⟩ hit
    exact notMem_empty z (empty ▸ (show z∈O∩((Subtype.val:F→X) ⁻¹' D) from ⟨within kz,hit⟩))
  have small:=sep _ avoid (kc.image _ continuous_subtype_val.continuousOn)
  obtain ⟨u,um,v,vm,uv⟩:=size
  exact uv (Subtype.ext (small (mem_image_of_mem _ um) (mem_image_of_mem _ vm)))

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp
variable {Z:Type} [TopologicalSpace Z] [T2Space Z] [LocallyConnectedSpace Z]

theorem quotient_cut_pairs (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (onto:Function.Surjective q)
    (equiv:∀g x,q (β g x)=α g (q x)) {h:G} {r s:Y} (hi:Function.Injective (fun z:ℤ=>h^z))
    (hp:Shadows m (repr r) (fun n=>h^n)) (hn:Shadows m (repr s) (fun n=>h⁻¹^n))
    (cut:¬IsPreconnected ({q r}:Set Z)ᶜ):q s=q r:=by
  by_contra diff
  let O:=({q r}:Set Z)ᶜ
  let K:=connectedComponentIn O (q s)
  have qs:q s∈O:=diff
  have op:IsOpen K:=isClosed_singleton.isOpen_compl.connectedComponentIn
  have qi:q s∈K:=mem_connectedComponentIn qs
  have fr (g:G) (fix:β g r=r):α g (q r)=q r:=(equiv g r).symm.trans (congrArg q fix)
  have fixR (n:Nat):α (h^n) (q r)=q r:=fr _ ((fixes_power_iff m C hyp hi hp _).mpr
    ⟨1,by decide,by simpa using ((Commute.self_pow h n).symm.eq)⟩)
  have fixS (n:Nat):α (h^n) (q s)=q s:=by
    have rr:β (h^n) r=r:=(fixes_power_iff m C hyp hi hp _).mpr
      ⟨1,by decide,by simpa using ((Commute.self_pow h n).symm.eq)⟩
    exact (equiv _ s).symm.trans (congrArg q ((poles_fixed_together m C hyp hi hp hn _).mp rr))
  have stable (n:Nat):α (h^n) '' K⊆K:=by
    have im:α (h^n) '' O=O:=by rw [show O=({q r}:Set Z)ᶜ from rfl,(α (h^n)).image_compl,image_singleton,fixR]
    have bound:=(α (h^n)).continuous.continuousOn.image_connectedComponentIn_subset qs
    simpa only [im,fixS] using bound
  have rev:Function.Injective (fun z:ℤ=>h⁻¹^z):=by intro a b eq;exact hi (by simpa using eq)
  have hp':Shadows m (repr r) (fun n=>(h⁻¹)⁻¹^n):=by simpa only [inv_inv] using hp
  have all:O⊆K:=by
    intro z zo
    obtain ⟨w,rfl⟩:=onto z
    have wr:w≠r:=fun e=>zo (congrArg q e)
    let _ : T2Space Y:=hausdorff_boundary m C hyp
    obtain ⟨N,hit⟩:=north_south m C hyp s r rev hn hp' (q ⁻¹' K) {w}ᶜ (op.preimage cont) qi
      isClosed_singleton.isOpen_compl wr.symm
    have after:q (β (h⁻¹^N) w)∈K:=hit N le_rfl w (fun t=>t rfl)
    rw [equiv,inv_pow,map_inv,Homeomorph.inv_apply] at after
    exact stable N ⟨_,after,(α (h^N)).apply_symm_apply _⟩
  apply cut;change IsPreconnected O;rw [show O=K from Subset.antisymm all (connectedComponentIn_subset O _)]
  exact isPreconnected_connectedComponentIn

open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible

theorem original_axes_in_cut_fiber {J I:Type} {A:Axes G J I} (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (onto:Function.Surjective q)
    (equiv:∀g x,q (β g x)=α g (q x)) (z:Z) (cut:¬IsPreconnected ({z}:Set Z)ᶜ)
    (con:IsConnected (q ⁻¹' {z})) (size:(q ⁻¹' {z}).Nontrivial)
    (O:Set Y) (op:IsOpen O) (hit:(O∩(q ⁻¹' {z})).Nonempty):
    ∃(u v:Y) (g:G) (j:J) (sign:Bool),let h:=axisGenerator g (A.gen (A.base j)) sign
      u∈O ∧ q u=z ∧ q v=z ∧ u≠v ∧ Function.Injective (fun n:ℤ=>h^n) ∧
      Shadows m (repr u) (fun n=>h^n) ∧ Shadows m (repr v) (fun n=>h⁻¹^n):=by
  classical
  let F:=q ⁻¹' {z}
  let D:= {p:Y | PeripheralRay m P (repr p).pt}
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  obtain ⟨⟨B,blocked⟩,embedded,C₀,hyp₀⟩:=OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  let _ : TotallySeparatedSpace (Dᶜ:Set Y):=nonperipheral_totally_separated m P sound big embedded C₀ hyp₀ B blocked
  have dense:=poles_dense_in_continuum D F (totallyDisconnectedSpace_subtype_iff.mp inferInstance)
    (isClosed_singleton.preimage cont) con size
  obtain ⟨x,xo,xf⟩:=hit
  obtain ⟨u,uo,du⟩:=dense_iff_inter_open.mp dense ((Subtype.val:F→Y) ⁻¹' O)
    (op.preimage continuous_subtype_val) ⟨⟨x,xf⟩,xo⟩
  obtain ⟨g,j,R,near⟩:=du
  obtain ⟨sign,shadow⟩:=peripheral_shadows m P big (repr u.val) g j R near
  let h:=axisGenerator g (A.gen (A.base j)) sign
  obtain ⟨hi,hp,_⟩:=tracks_axis_generator m C hyp u.val g (A.gen (A.base j)) sign (axis_injective big j) shadow
  obtain ⟨v,ne,hn⟩:=opposite_endpoint m C hyp u.val hi hp
  have uz:q u.val=z:=u.2
  have vz:q v=q u.val:=quotient_cut_pairs m C hyp α q cont onto equiv hi hp hn (uz ▸ cut)
  exact ⟨u.val,v,g,j,sign,uo,uz,vz.trans uz,ne.symm,hi,hp,hn⟩

#print axioms original_axes_in_cut_fiber
#print axioms poles_dense_in_continuum
#print axioms quotient_cut_pairs
end WellNestedWordProblem.Geometry.RayBoundary
