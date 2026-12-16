import WellNestedWordProblem.RelativeSurfaceMaps.MarkedCoordinates
import WellNestedWordProblem.RelativeSurfaceMaps.LeafStars
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Partial
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.BassSerre MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.BassSerre.PathImmersion.Peripheral
attribute [local instance] WNPlane.projectInstance
variable {I E K C H U:Type} {X J:I→Type} [Group H] {t:Rooted U} {a:Action H U t}
variable (B:BoundarySystem a X J C) (p:(E×Bool)⊕K≃(i:I)×J i)
variable (T:Choice (source (wired p)) (target (wired p))) (S:Welding B p)
variable (ls:List E) (all:∀e,e∈ls)
local notation "D" => shape p B.w T
local notation "d" => values B p T S
local notation "map_" => φ B p T S ls all
noncomputable abbrev globalNeighbor (z:(i:I)×J i):=a.act (frame D d (.inl z.1)) (neighbor B z)
noncomputable abbrev globalWord (z:(i:I)×J i):=FreeGroup.lift ((names D ls all).vertex z.1) (value FreeGroup.of (B.w z.1 z.2))

theorem compare (i:I) (z w:(i:I)×J i) (src:z.1=i) (dst:w.1=i) (x:(diagram D ls all).localGroup i)
    (hit:a.act (map_ x.val) (globalNeighbor B p T S z)=globalNeighbor B p T S w):
    z=w ∧ x.val∈Subgroup.zpowers (globalWord B p T ls all w):=by
  obtain ⟨j,z⟩:=z;obtain ⟨k,w⟩:=w
  change j=i at src;change k=i at dst;subst j;subst k
  obtain ⟨b,hb⟩:=x.property
  change FreeGroup.lift ((names D ls all).vertex i) b=x.val at hb
  rw [←hb,framed_vertex] at hit
  have h:a.act (B.f i b) (neighbor B ⟨i,z⟩)=neighbor B ⟨i,w⟩:=by
    apply cancel_act a (frame D d (.inl i))
    change a.act (frame D d (.inl i)*FreeGroup.lift (localMap B i) b*(frame D d (.inl i))⁻¹)
      (a.act (frame D d (.inl i)) (neighbor B ⟨i,z⟩))=a.act (frame D d (.inl i)) (neighbor B ⟨i,w⟩) at hit
    simpa only [local_lift,←act_mul,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hit
  obtain ⟨same,n,hn⟩:=B.stars i _ _ b h
  refine ⟨congrArg (Sigma.mk i) same,n,?_⟩
  change (value FreeGroup.of (B.w i w))^n=b at hn
  change (FreeGroup.lift ((names D ls all).vertex i) (value FreeGroup.of (B.w i w)))^n=x.val
  rw [←map_zpow,hn,hb]

theorem socket_at (i:I) (e:Socket D (.inl i)):
    nbr D ls all a map_ (place B p T S) e=globalNeighbor B p T S ⟨i,name p B.w T i e⟩:=by
  rw [framed_neighbor,assigned]

noncomputable def leaves:LeafData (treeMap B p T S ls all) (fun k:K=>.inl (openPort p k).1)
    (rawRim B p T ls) (peak B p T S):=by
  apply LeafData.ofOutgoing _ (reversible D ls all)
  · intro k; exact ⟨wordAt B p k,(local_eq B p T ls all k).symm⟩
  · exact peak_fixed B p T S ls all
  · exact peak_adj B p T S ls all
  · intro u w e k eq g hit
    subst u
    let socket:Socket D (.inl (openPort p k).1):=⟨w,e⟩
    change a.act (map_ g.val) (nbr D ls all a map_ (place B p T S) socket)=peak B p T S k at hit
    rw [socket_at,peak_at] at hit
    have bad:=(compare B p T S ls all (openPort p k).1 ⟨_,name p B.w T _ socket⟩ (openPort p k) rfl rfl g hit).1
    obtain ⟨q,hq⟩:=used_name p B.w T _ socket
    exact unused_ p k ⟨q,hq.trans bad⟩
  · intro i j u hi hj x hit
    subst u
    have at_:(openPort p j).1=(openPort p i).1:=(Sum.inl.inj hj).symm
    rw [peak_at,peak_at] at hit
    obtain ⟨same,inside⟩:=compare B p T S ls all _ (openPort p j) (openPort p i) at_ rfl x hit
    exact ⟨(Sum.inr.inj (p.injective same)).symm,by rw [local_eq B p T ls all];exact inside⟩
#print axioms leaves
end WellNestedWordProblem.SurfaceGraph.Sewing.Partial
