import WNGeometryCountableBoundary
import Mathlib.Topology.Separation.Regular

/-! The complement of the countable pole set is totally separated.
Consequently every component of every nonempty open part of the
ordinary boundary contains a pole. We use boundary bumping for compact
connected Hausdorff spaces instead of assuming local connectedness. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Filter Topology
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem clopen_around_component {x:X} {U:Set X} (op:IsOpen U) (inside:connectedComponent x⊆U):
    ∃A:Set X,IsClopen A ∧ x∈A ∧ A⊆U:=by
  let I:={s:Set X // IsClopen s ∧ x∈s}
  let _ : Nonempty I:=⟨⟨univ,isClopen_univ,mem_univ _⟩⟩
  let F:=fun i:I=>i.val
  have dir:Directed (·⊇·) F:=fun i j=>⟨⟨i.val∩j.val,i.2.1.inter j.2.1,i.2.2,j.2.2⟩,inter_subset_left,inter_subset_right⟩
  have all:(⋂i,F i)⊆U:=by rw [←connectedComponent_eq_iInter_isClopen];exact inside
  obtain ⟨i,sub⟩:=exists_subset_nhds_of_isCompact dir (fun i=>i.2.1.1.isCompact)
    (mem_nhdsSet_iff_exists.mpr ⟨U,op,all,Subset.rfl⟩)
  exact ⟨i.1,i.2.1,i.2.2,sub⟩

theorem compact_component_bumps [ConnectedSpace X] (F:Set X) (cl:IsClosed F) (proper:F≠univ)
    (x:X) (hx:x∈F):∃y∈connectedComponentIn F x,y∉interior F:=by
  classical
  let _ : CompactSpace F:=isCompact_iff_compactSpace.mp cl.isCompact
  let a:F:=⟨x,hx⟩
  by_contra! no
  have stay:connectedComponent a⊆(Subtype.val:F→X) ⁻¹' interior F:=by
    intro y hy;apply no;rw [connectedComponentIn_eq_image hx];exact mem_image_of_mem _ hy
  obtain ⟨B,bc,ab,inside⟩:=clopen_around_component (isOpen_interior.preimage continuous_subtype_val) stay
  let D:=(Subtype.val:F→X) '' B
  have dc:IsClosed D:=cl.isClosedMap_subtype_val _ bc.1
  obtain ⟨V,vo,vB⟩:=isOpen_induced_iff.mp bc.2
  have e:D=V∩interior F:=by
    ext z;constructor
    · rintro ⟨w,wb,rfl⟩;exact ⟨(show w∈(Subtype.val:F→X) ⁻¹' V from vB ▸ wb),inside wb⟩
    · rintro ⟨zv,zf⟩
      exact ⟨⟨z,interior_subset zf⟩,vB ▸ zv,rfl⟩
  have dop:IsOpen D:=e ▸ vo.inter isOpen_interior
  have non:D.Nonempty:=⟨x,a,ab,rfl⟩
  have full:D=univ:=(isClopen_iff.mp ⟨dc,dop⟩).resolve_left non.ne_empty
  apply proper;apply eq_univ_of_forall;intro y
  obtain ⟨v,_,yv⟩:=(show y∈D from full ▸ mem_univ _)
  exact yv ▸ v.2

theorem open_component_has_continuum [ConnectedSpace X] [Nontrivial X] (O:Set X)
    (op:IsOpen O) (x:X) (xo:x∈O):∃K:Set X,IsClosed K ∧ IsPreconnected K ∧ x∈K ∧ K⊆O ∧ K.Nontrivial:=by
  classical
  by_cases full:O=univ
  · subst O;exact ⟨univ,isClosed_univ,isPreconnected_univ,mem_univ _,subset_rfl,nontrivial_univ⟩
  obtain ⟨F,neigh,cl,sub⟩:=exists_mem_nhds_isClosed_subset (op.mem_nhds xo)
  have xi:x∈interior F:=mem_interior_iff_mem_nhds.mpr neigh
  have xf:=interior_subset xi
  let K:=connectedComponentIn F x
  obtain ⟨y,hy,n⟩:=compact_component_bumps F cl (fun eq=>full (eq_univ_of_univ_subset (eq ▸ sub))) x xf
  have kc:IsClosed K:=by rw [show K=connectedComponentIn F x from rfl,connectedComponentIn_eq_image xf];exact cl.isClosedMap_subtype_val _ isClosed_connectedComponent
  exact ⟨K,kc,isPreconnected_connectedComponentIn,mem_connectedComponentIn xf,
    (connectedComponentIn_subset F x).trans sub,⟨x,mem_connectedComponentIn xf,y,hy,fun eq=>n (eq ▸ xi)⟩⟩

theorem open_component_meets_poles [ConnectedSpace X] [Nontrivial X] (P:Set X)
    (td:TotallySeparatedSpace (Pᶜ:Set X)) (O:Set X) (op:IsOpen O) (x:X) (xo:x∈O):
    ∃p∈P,p∈connectedComponentIn O x:=by
  classical
  obtain ⟨K,_,kc,xk,inside,size⟩:=open_component_has_continuum O op x xo
  have hit:(K∩P).Nonempty:=by
    by_contra! miss
    have away:K⊆Pᶜ:=fun z zk zp=>notMem_empty z (miss ▸ (show z∈K∩P from ⟨zk,zp⟩))
    let Z:=Pᶜ
    let _ : TotallySeparatedSpace Z:=td
    have pre:IsPreconnected ((Subtype.val:Z→X) ⁻¹' K):=by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      rw [Set.image_preimage_eq_inter_range,Subtype.range_val,inter_eq_left.mpr away]
      exact kc
    have one:=pre.subsingleton
    obtain ⟨a,ha,b,hb,diff⟩:=size
    exact diff (congrArg Subtype.val (one (show (⟨a,away ha⟩:Z)∈(Subtype.val:Z→X) ⁻¹' K from ha)
      (show (⟨b,away hb⟩:Z)∈(Subtype.val:Z→X) ⁻¹' K from hb)))
  obtain ⟨p,pk,pp⟩:=hit
  exact ⟨p,pp,kc.subset_connectedComponentIn xk inside pk⟩

theorem open_components_countable [ConnectedSpace X] [Nontrivial X] (P:Set X) (count:P.Countable)
    (td:TotallySeparatedSpace (Pᶜ:Set X)) (O:Set X) (op:IsOpen O):
    {K:Set X | ∃x∈O,K=connectedComponentIn O x}.Countable:=by
  apply (count.image (connectedComponentIn O)).mono
  rintro K ⟨x,xo,rfl⟩
  obtain ⟨p,pp,inC⟩:=open_component_meets_poles P td O op x xo
  exact ⟨p,pp,(connectedComponentIn_eq inC).symm⟩

#print axioms open_components_countable
end WellNestedWordProblem.Geometry.RayBoundary
