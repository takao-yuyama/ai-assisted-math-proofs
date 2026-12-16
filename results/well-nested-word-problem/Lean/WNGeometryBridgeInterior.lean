import WNGeometryBoundaryHulls
import WNGeometryMinimalBridges

/-! In a finite gluing of two closed sets each inherits local
connectedness. In a locally connected irreducible two-point bridge
each interior point separates its endpoints. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Filter Topology
variable {X:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

theorem locally_connected_closed_piece [LocallyConnectedSpace X] {K L:Set X} (kc:IsClosed K) (lc:IsClosed L)
    (full:K∪L=univ) (seam:(K∩L).Finite):LocallyConnectedSpace K:=by
  classical
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U nh
  obtain ⟨U',sub,op,xin⟩:=mem_nhds_iff.mp nh
  obtain ⟨V,vo,eq⟩:=Topology.IsInducing.subtypeVal.isOpen_iff.mp op
  have xv:x.val∈V:=by change x∈Subtype.val ⁻¹' V; rwa [eq]
  let cut:=(K∩L)\{x.val}
  have co:IsOpen cutᶜ:=(show cut.Finite from seam.sdiff).isClosed.isOpen_compl
  have xo:x.val∈V∩cutᶜ:=⟨xv,fun t=>t.2 rfl⟩
  obtain ⟨O,os,oo,xx,oc⟩:=locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstanceAs (LocallyConnectedSpace X)) x.val _ ((vo.inter co).mem_nhds xo)
  obtain ⟨F,fc,fcon,inter,fo⟩:=compact_connected_hull oo oc (isCompact_singleton (x:=x.val))
    (singleton_subset_iff.mpr xx)
  have xin:x.val∈interior F:=inter rfl
  have cover:(F∩K)∪(F∩L)=F:=by rw [←inter_union_distrib_left,full,inter_univ]
  have meeting:(F∩K)∩(F∩L)⊆{x.val}:=by
    intro z h; by_contra zne
    exact (os (fo h.1.1)).2 ⟨⟨h.1.2,h.2.2⟩,zne⟩
  have fkc:=leaf_piece x.val (fc.isClosed.inter kc) (fc.isClosed.inter lc) meeting ⟨interior_subset xin,x.property⟩
    (cover.symm ▸ fcon.2)
  refine ⟨Subtype.val ⁻¹' F,?_,Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_,?_⟩
  · exact continuous_subtype_val.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp xin)
  · rw [image_preimage_eq_inter_range,Subtype.range_val]; exact fkc
  · intro z hz; apply sub; rw [←eq]; exact (os (fo hz)).1

theorem interior_separates {K:Set X} {p q:X} (minK:Minimal (Bridge p q) K)
    [LocallyConnectedSpace K] (x:K) (xp:x.val≠p):
    (⟨q,minK.prop.2.2.2⟩:K)∉connectedComponentIn ({x}:Set K)ᶜ ⟨p,minK.prop.2.2.1⟩:=by
  let _ : CompactSpace K:=isCompact_iff_compactSpace.mp minK.prop.1.isCompact
  let u:K:=⟨p,minK.prop.2.2.1⟩; let v:K:=⟨q,minK.prop.2.2.2⟩
  let Z:=connectedComponentIn ({x}:Set K)ᶜ u
  have ax:u∈({x}:Set K)ᶜ:=fun eq=>xp (congrArg Subtype.val (show u=x from eq)).symm
  intro there; change v∈Z at there
  have zo:IsOpen Z:=isClosed_singleton.isOpen_compl.connectedComponentIn
  have meet:({u,v}:Set K)⊆Z:=by
    intro z hz; exact (show z=u ∨ z=v from hz).elim (fun e=>e.symm ▸ mem_connectedComponentIn ax) (fun e=>e.symm ▸ there)
  obtain ⟨D,dc,dcon,inside,bound⟩:=compact_connected_hull zo (isConnected_connectedComponentIn_iff.mpr ax) ((finite_singleton v).insert u).isCompact meet
  let W:=(Subtype.val:K→X) '' D
  have wc:IsClosed W:=(dc.image continuous_subtype_val).isClosed
  have wp:p∈W:=⟨u,interior_subset (inside (by simp)),rfl⟩
  have wq:q∈W:=⟨v,interior_subset (inside (by simp)),rfl⟩
  have eq:W=K:=minK.eq_of_le ⟨wc,dcon.2.image _ continuous_subtype_val.continuousOn,wp,wq⟩ (by rintro _ ⟨a,_,rfl⟩; exact a.property)
  have mem:x.val∈W:=eq.symm ▸ x.property
  obtain ⟨a,ad,match_⟩:=mem
  exact connectedComponentIn_subset _ _ (bound ad) (Subtype.ext match_)

#print axioms locally_connected_closed_piece
#print axioms interior_separates
end WellNestedWordProblem.Geometry.RayBoundary
