import WNGeometryConicalPoints
import WNGeometrySingletonCuts
import WNBoundaryNoGlobalCut

/-! For the ordinary boundary of a one-ended hyperbolic group, local
connectedness, absence of global cut points, and aposyndesis agree.
The conical limit pair of any hypothetical cut point fails aposyndesis. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Filter Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

def AposyndeticAt {X:Type} [TopologicalSpace X] (b a:X):Prop:=
  ∃K:Set X,IsClosed K ∧ IsPreconnected K ∧ b∈interior K ∧ a∉K

theorem aposyndetic_of_locally_connected {X:Type} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]
    {a b:X} (ne:a≠b):AposyndeticAt b a:=by
  obtain ⟨U,V,uo,vo,bu,av,dis⟩:=t2_separation ne.symm
  obtain ⟨W,wu,wo,bw,connected⟩:=locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    (inferInstanceAs (LocallyConnectedSpace X)) b U (uo.mem_nhds bu)
  have miss:closure W⊆Vᶜ:=closure_minimal (wu.trans (fun _ h=>Set.disjoint_left.mp dis h)) vo.isClosed_compl
  exact ⟨closure W,isClosed_closure,connected.isPreconnected.closure,interior_mono subset_closure (wo.interior_eq.symm ▸ bw),fun h=>miss h av⟩

theorem global_cut_nonaposyndetic (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ):
    ∃(a b:Y) (φ:Nat→Nat),a≠b ∧ StrictMono φ ∧
      Tendsto (fun n=>β ((repr p).pt (φ n))⁻¹ p) atTop (𝓝 a) ∧
      (∀x:Y,x≠p→Tendsto (fun n=>β ((repr p).pt (φ n))⁻¹ x) atTop (𝓝 b)) ∧
      ∀g:G,¬AposyndeticAt (β g b) (β g a):=by
  obtain ⟨a,b,φ,ab,mono,atP,away⟩:=conical_recenter m C hyp p
  refine ⟨a,b,φ,ab,mono,atP,away,?_⟩
  rintro g ⟨K,closed,conn,bi,ao⟩
  let f (n:Nat):Y≃ₜY:=(β ((repr p).pt (φ n))⁻¹).trans (β g)
  exact cut (conical_uncut_of_connected_side p (β g a) (β g b) f
    (((β g).continuous.tendsto a).comp atP) (fun x ne=>((β g).continuous.tendsto b).comp (away x ne)) K closed conn ao bi)

include C hyp in
theorem uncut_of_aposyndetic (ap:∀a b:Y,a≠b→AposyndeticAt b a) (p:Y):IsPreconnected ({p}:Set Y)ᶜ:=by
  by_contra cut
  obtain ⟨a,b,_,ne,_,_,_,bad⟩:=global_cut_nonaposyndetic m C hyp p cut
  have yes:=ap a b ne;apply bad 1;simpa using yes

include C hyp in
theorem uncut_iff_locally_connected [Infinite G] (ends:OneEnded ev):
    (∀p:Y,IsPreconnected ({p}:Set Y)ᶜ) ↔ LocallyConnectedSpace Y:=by
  constructor
  · exact locally_connected_of_uncut m C hyp ends
  · intro lc
    let _ : T2Space Y:=hausdorff_boundary m C hyp
    exact uncut_of_aposyndetic m C hyp (fun _ _ ne=>aposyndetic_of_locally_connected ne)

theorem global_cut_unsplit_pair [ConnectedSpace Y] (p:Y) (cut:¬IsPreconnected ({p}:Set Y)ᶜ):
    ∃a b:Y,a≠b ∧ ∀g:G,∀z:Y,∀U:SingletonCut z,(β g a∉U.right → β g b∈U.left) ∧
      (β g b∉U.right → β g a∈U.left):=by
  obtain ⟨a,b,φ,ab,mono,ap,bp,bad⟩:=global_cut_nonaposyndetic m C hyp p cut
  refine ⟨a,b,ab,?_⟩;intro g z U
  let f (n:Nat):Y≃ₜY:=(β ((repr p).pt (φ n))⁻¹).trans (β g)
  have ap':Tendsto (fun n=>f n p) atTop (𝓝 (β g a)):=((β g).continuous.tendsto a).comp ap
  have bp' (x:Y) (xp:x≠p):Tendsto (fun n=>f n x) atTop (𝓝 (β g b)):=((β g).continuous.tendsto b).comp (bp x xp)
  constructor
  · intro ar;by_contra bl
    exact cut (conical_uncut_of_point_cut p _ _ z f ap' bp' U.left U.right U.leftClosed U.rightClosed U.cover U.seam ar bl)
  · intro br;by_contra al
    exact cut (conical_uncut_of_point_cut p _ _ z f ap' bp' U.right U.left U.rightClosed U.leftClosed ((union_comm ..).trans U.cover)
      ((inter_comm ..).trans U.seam) al br)

#print axioms global_cut_unsplit_pair
#print axioms global_cut_nonaposyndetic
#print axioms uncut_iff_locally_connected
end WellNestedWordProblem.Geometry.RayBoundary
