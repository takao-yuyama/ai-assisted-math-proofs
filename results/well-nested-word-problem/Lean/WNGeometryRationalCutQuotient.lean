import WNGeometryRationalCutTopology
import Mathlib.Topology.Maps.Proper.Basic

/-! The rational-cut quotient carries its actual compact Hausdorff
quotient topology and an action induced by the group of homeomorphisms. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Topology
variable {X:Type} [TopologicalSpace X] [ConnectedSpace X]

abbrev RationalQuot (X:Type) [TopologicalSpace X] [ConnectedSpace X]:=Quotient (rationalCutSetoid X)

def rationalProjection:X→RationalQuot X:=Quotient.mk _

theorem rational_fiber (x:X):rationalProjection ⁻¹' {rationalProjection x}=rationalCutClass x:=by
  ext y;change rationalProjection y=rationalProjection x ↔ (rationalCutSetoid X).r x y
  exact eq_comm.trans Quotient.eq

theorem rational_projection_closed [CompactSpace X]:IsClosedMap (@rationalProjection X _ _):=by
  intro B bc
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  have e:rationalProjection ⁻¹' (rationalProjection '' B)=
      Prod.snd '' ({p:X×X | (rationalCutSetoid X).r p.1 p.2}∩(B×ˢuniv)):=by
    ext y;constructor
    · rintro ⟨x,xb,eq⟩;exact ⟨(x,y),⟨Quotient.exact eq,xb,mem_univ _⟩,rfl⟩
    · rintro ⟨⟨x,v⟩,⟨rel,xb,_⟩,rfl⟩;exact ⟨x,xb,Quotient.sound rel⟩
  change IsClosed (rationalProjection ⁻¹' (rationalProjection '' B))
  rw [e];exact isClosedMap_snd_of_compactSpace _ (rational_cut_closed.inter (bc.prod isClosed_univ))

theorem rational_quotient_hausdorff [CompactSpace X] [T2Space X]:T2Space (RationalQuot X):=by
  classical
  rw [t2Space_iff]
  intro z w ne
  obtain ⟨x,rfl⟩:=Quotient.exists_rep z
  obtain ⟨y,rfl⟩:=Quotient.exists_rep w
  let π:=@rationalProjection X _ _
  have dis:Disjoint (rationalCutClass x) (rationalCutClass y):=by
    apply Set.disjoint_left.mpr
    intro c xc yc;exact ne (Quotient.sound ((rationalCutSetoid X).trans xc ((rationalCutSetoid X).symm yc)))
  obtain ⟨u,v,uo,vo,xu,yv,apart⟩:=normal_separation (rational_class_closed x) (rational_class_closed y) dis
  have good (p:X) (U:Set X) (sub:rationalCutClass p⊆U):π p∈(π '' Uᶜ)ᶜ:=by
    rintro ⟨a,au,e⟩;exact au (sub (Quotient.exact e.symm))
  refine ⟨(π '' uᶜ)ᶜ,(π '' vᶜ)ᶜ,(rational_projection_closed _ uo.isClosed_compl).isOpen_compl,
    (rational_projection_closed _ vo.isClosed_compl).isOpen_compl,good _ _ xu,good _ _ yv,?_⟩
  apply Set.disjoint_left.mpr
  rintro i a b
  obtain ⟨t,rfl⟩:=Quotient.exists_rep i
  have tu:t∈u:=by by_contra h;exact a (mem_image_of_mem π h)
  have tv:t∈v:=by by_contra h;exact b (mem_image_of_mem π h)
  exact Set.disjoint_left.mp apart tu tv

noncomputable def rationalHomeomorph (f:X≃ₜX):RationalQuot X≃ₜRationalQuot X where
  toFun:=rationalCutMap f
  invFun:=rationalCutMap f.symm
  left_inv:=by intro z;induction z using Quotient.ind with | _ x => change rationalProjection (f.symm (f x))=_;rw [f.symm_apply_apply];rfl
  right_inv:=by intro z;induction z using Quotient.ind with | _ x => change rationalProjection (f (f.symm x))=_;rw [f.apply_symm_apply];rfl
  continuous_toFun:=isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp f.continuous)
  continuous_invFun:=isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp f.symm.continuous)

noncomputable def rationalAction {G:Type} [Group G] (α:G→*X≃ₜX):G→*RationalQuot X≃ₜRationalQuot X where
  toFun g:=rationalHomeomorph (α g)
  map_one':=by ext z;induction z using Quotient.ind with | _ x => change rationalProjection (α 1 x)=rationalProjection x;rw [map_one];rfl
  map_mul' a b:=by ext z;induction z using Quotient.ind with | _ x => change rationalProjection (α (a*b) x)=rationalProjection (α a (α b x));rw [map_mul,Homeomorph.mul_apply]

#print axioms rational_quotient_hausdorff
#print axioms rationalAction
end WellNestedWordProblem.Geometry.RayBoundary
