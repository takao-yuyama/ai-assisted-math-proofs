import WNBassCylinderDirections
import WNBassNonabelianVertex
import WNBoundedFiniteAction
import WNGrammarCommensuratorFG
import WNGeometryTorsionFreeCyclic
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open MullerSchupp.ParentCosets (InfiniteOrder)
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
variable (live:LiveEdges a) (cyclic:CyclicEdges a)
variable (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
noncomputable abbrev cylinderAction:=action a (direction live) (direction_preserved live (WNPlane.no_plane m wp) cyclic)
local notation "A" => cylinderAction live cyclic m wp
include cyclic in
theorem rim_fixes_center (no:¬Nonempty (WNPlane.PlaneEmbedding G)) (u:Upper t) {g:G}
    (rim:g∈Rim (a:=a) (downward u)):
    moveCenter a (direction live) g (cylinder t (direction live) u)=cylinder t (direction live) u:=by
  rw [moves_cylinder a _ (direction_preserved live no cyclic)]
  apply congrArg
  apply ends_unique t _ (Or.inl ⟨rfl,rfl⟩ : Ends t u u.val (t.parent u.val))
  have eq:=moveEdge_spec a g u
  change a.act g u.val=u.val ∧ a.act g (t.parent u.val)=t.parent u.val at rim
  rwa [rim.1,rim.2] at eq

theorem center_cyclic (tf:∀x:G,IsOfFinOrder x→x=1) (c:Center t (direction live)) :
    IsCyclic (Fix A (.inr c)):=by
  obtain ⟨u,eq⟩:=c.property
  have same:cylinder t (direction live) u=c:=Subtype.ext eq
  rw [←same]
  let z:=axis live u
  have all:=WNPlane.VirtualCentralizer.finite_action_of_torsionfree_index (⊤:Subgroup G) (fun x _=>tf x)
  let _ :=WNPlane.Axes.vc_of_fg WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite m wp z (axis_live live u)
    (WNPlane.CommensuratorSpines.commensurator_fg m wp all z (axis_live live u))
  let le:=center_stabilizer live (WNPlane.no_plane m wp) cyclic u
  let _ :=Group.IsVirtuallyCyclic.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
  apply WellNestedWordProblem.Geometry.CyclicStabilizers.torsionfree_cyclic
  intro x finite
  apply Subtype.ext
  obtain ⟨n,p,eq⟩:=finite.exists_pow_eq_one
  exact tf x (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,congrArg Subtype.val eq⟩)

theorem center_nonempty (c:Center t (direction live)) : ∃x:G,InfiniteOrder x ∧ x∈Fix A (.inr c):=by
  obtain ⟨u,eq⟩:=c.property
  have same:cylinder t (direction live) u=c:=Subtype.ext eq
  exact ⟨axis live u,axis_live live u,same ▸ congrArg Sum.inr (rim_fixes_center live cyclic (WNPlane.no_plane m wp) u (axis_ends live u))⟩

theorem seam_live (v:V) (c:Center t (direction live)) (h:Touches t (direction live) v c) :
    ∃x:G,InfiniteOrder x ∧ x∈Fix A (.inl v) ⊓ Fix A (.inr c):=by
  obtain ⟨u,rfl,hit⟩:=h
  have atV:a.act (axis live u) v=v:=by rcases hit with rfl|rfl; exact (axis_ends live u).1; exact (axis_ends live u).2
  exact ⟨axis live u,axis_live live u,congrArg Sum.inl atV,congrArg Sum.inr (rim_fixes_center live cyclic (WNPlane.no_plane m wp) u (axis_ends live u))⟩

theorem seam_cyclic (tf:∀x:G,IsOfFinOrder x→x=1) (v:V) (c:Center t (direction live)) (h:Touches t (direction live) v c) :
    Nonempty (Multiplicative ℤ≃*(Fix A (.inl v) ⊓ Fix A (.inr c):Subgroup G)):=by
  let K:Subgroup G:=Fix A (.inl v) ⊓ Fix A (.inr c)
  let _ :=center_cyclic live cyclic m wp tf c
  let _ : IsCyclic K:=Subgroup.isCyclic_of_le (inf_le_right : K≤Fix A (.inr c))
  obtain ⟨x,inf,mem⟩:=seam_live live cyclic m wp v c h
  let y:K:=⟨x,mem⟩
  have never:¬IsOfFinOrder y:=by
    intro fin
    obtain ⟨n,p,eq⟩:=fin.exists_pow_eq_one
    exact (WNPlane.MapDirections.infinite_iff x).mp inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,congrArg Subtype.val eq⟩)
  let _ : Infinite K:=Infinite.of_injective (fun n:Int=>y^n) (injective_zpow_iff_not_isOfFinOrder.mpr never)
  exact ⟨intEquivOfZPowersEqTop _ (isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic K›).choose_spec⟩

#print axioms center_cyclic
#print axioms seam_cyclic
end WellNestedWordProblem.BassSerre.Cylinders
