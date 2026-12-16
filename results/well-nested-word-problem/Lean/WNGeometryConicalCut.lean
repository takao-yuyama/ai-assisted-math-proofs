import WNGeometryRecenterPair
import WNGeometryNorthSouth
import Mathlib.Topology.Connected.Separation

/-! A conical limit pair cannot lie on opposite sides of a singleton
cut when the starting point is a global cut point. Local connectedness
of the continuum is not needed. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Filter Topology
variable {X:Type} [TopologicalSpace X]

theorem connected_singleton_side [ConnectedSpace X] (A B:Set X) (p:X)
    (ac:IsClosed A) (bc:IsClosed B) (all:A∪B=univ) (seam:A∩B={p}):IsPreconnected A:=by
  apply isPreconnected_closed_iff.mpr
  intro U V uc vc cover hu hv
  have pp:p∈A∩B:=seam ▸ mem_singleton p
  have pside:=cover pp.1
  have go {U V:Set X} (uc:IsClosed U) (vc:IsClosed V) (cover:A⊆U∪V)
      (pv:p∈V) (hu:(A∩U).Nonempty): (A∩(U∩V)).Nonempty:=by
    let D:=A∩U;let E:=B∪(A∩V)
    have total:(univ:Set X)⊆D∪E:=by
      intro t _
      rcases (show t∈A∪B from all ▸ mem_univ _) with tA|tB
      · rcases cover tA with tu|tv
        · exact Or.inl ⟨tA,tu⟩
        · exact Or.inr (Or.inr ⟨tA,tv⟩)
      · exact Or.inr (Or.inl tB)
    have both:=isPreconnected_closed_iff.mp (isPreconnected_univ (α:=X)) D E (ac.inter uc) (bc.union (ac.inter vc)) total
      (by simpa [D] using hu) (show (univ∩E).Nonempty from ⟨p,mem_univ _,Or.inl pp.2⟩)
    obtain ⟨w,_,⟨wa,wu⟩,wb|wv⟩:=both
    · have wp:w=p:=show w∈({p}:Set X) from seam ▸ (show w∈A∩B from ⟨wa,wb⟩)
      exact ⟨w,wa,wu,wp ▸ pv⟩
    · exact ⟨w,wa,wu,wv.2⟩
  rcases pside with pu|pv
  · obtain ⟨w,wa,wv,wu⟩:=go vc uc ((union_comm U V) ▸ cover) pu hv
    exact ⟨w,wa,wu,wv⟩
  · exact go uc vc cover pv hu

theorem conical_uncut_of_connected_side (p a b:X) (h:Nat→X≃ₜX)
    (ap:Tendsto (fun n=>h n p) atTop (𝓝 a))
    (bp:∀x:X,x≠p→Tendsto (fun n=>h n x) atTop (𝓝 b))
    (K:Set X) (kc:IsClosed K) (conn:IsPreconnected K) (outside:a∉K) (inside:b∈interior K):
    IsPreconnected ({p}ᶜ:Set X):=by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have ax:∀ᶠ n in atTop,h n p∉K:=ap (kc.isOpen_compl.mem_nhds outside)
  have bx:∀ᶠ n in atTop,h n x∈interior K:=bp x hx (isOpen_interior.mem_nhds inside)
  have by':∀ᶠ n in atTop,h n y∈interior K:=bp y hy (isOpen_interior.mem_nhds inside)
  obtain ⟨n,an,xn,yn⟩:=(ax.and (bx.and by')).exists
  let L:=(h n) ⁻¹' K
  refine ⟨L,?_,(show h n x∈K from interior_subset xn),(show h n y∈K from interior_subset yn),?_⟩
  · exact fun z hz eq=>an (show h n p∈K from (show z=p from eq) ▸ hz)
  · exact (h n).isPreconnected_image.mp (by rwa [(h n).image_preimage])

theorem conical_uncut_of_point_cut [ConnectedSpace X] (p a b z:X) (h:Nat→X≃ₜX)
    (ap:Tendsto (fun n=>h n p) atTop (𝓝 a))
    (bp:∀x:X,x≠p→Tendsto (fun n=>h n x) atTop (𝓝 b))
    (A B:Set X) (ac:IsClosed A) (bc:IsClosed B) (all:A∪B=univ) (seam:A∩B={z})
    (aA:a∉B) (bB:b∉A):IsPreconnected ({p}ᶜ:Set X):=by
  have into:Aᶜ⊆B:=fun t h=>(show t∈A∪B from all ▸ mem_univ t).resolve_left h
  have inside:b∈interior B:=interior_mono into ((ac.isOpen_compl.interior_eq).symm ▸ bB)
  exact conical_uncut_of_connected_side p a b h ap bp B bc (connected_singleton_side B A z bc ac ((union_comm B A).trans all) ((inter_comm B A).trans seam)) aA inside

#print axioms conical_uncut_of_point_cut
end WellNestedWordProblem.Geometry.RayBoundary
