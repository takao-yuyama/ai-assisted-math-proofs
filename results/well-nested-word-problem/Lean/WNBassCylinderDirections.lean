import WNBassCylinderAction
import WNBassCommensuratingTree
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex MullerSchupp.ParentCosets
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t}
variable (live:LiveEdges a)
noncomputable def axis (u:Upper t):G:=(live u.val (t.parent u.val) (downward u).edge).choose
theorem axis_live (u:Upper t):InfiniteOrder (axis live u):=(live _ _ (downward u).edge).choose_spec.1
theorem axis_ends (u:Upper t):a.act (axis live u) u.val=u.val ∧ a.act (axis live u) (t.parent u.val)=t.parent u.val:=
  (live _ _ (downward u).edge).choose_spec.2
def direction (u:Upper t):Set G:={x|Related (axis live u) x}
theorem direction_eq {u v:Upper t}:direction live u=direction live v ↔ Related (axis live u) (axis live v):=by
  constructor
  · intro eq; have h:axis live v∈direction live v:=related_refl _
    rwa [←eq] at h
  · intro rel; ext x; exact ⟨related_trans (related_symm rel),related_trans rel⟩

theorem conjugate_fixes {x:V} {b:G} (g:G) (h:a.act b x=x) : a.act (conj g b) (a.act g x)=a.act g x:=by
  change a.act (g*b*g⁻¹) (a.act g x)=_
  rw [←act_mul,inv_mul_cancel_right,act_mul,h]
theorem moved_axis (g:G) (u:Upper t):conj g (axis live u)∈Rim (a:=a) (downward (moveEdge a g u)):=by
  obtain ⟨l,r⟩:=axis_ends live u
  have one:=conjugate_fixes g l
  have two:=conjugate_fixes g r
  change a.act _ (moveEdge a g u).val=(moveEdge a g u).val ∧ a.act _ (t.parent (moveEdge a g u).val)=t.parent (moveEdge a g u).val
  rcases moveEdge_spec a g u with ⟨h,k⟩|⟨h,k⟩
  · rw [k,h]; exact ⟨one,two⟩
  · rw [k,h]; exact ⟨two,one⟩

theorem equivariant (no:¬Nonempty (WNPlane.PlaneEmbedding G)) (cyclic:CyclicEdges a) (g:G) (u:Upper t) :
    Related (conj g (axis live u)) (axis live (moveEdge a g u)):=by
  let e:=downward (moveEdge a g u)
  let x:Rim (a:=a) e:=⟨_,moved_axis live g u⟩
  let y:Rim (a:=a) e:=⟨_,axis_ends live _⟩
  obtain ⟨z,span⟩:=cyclic e
  obtain ⟨n,hn⟩:=span x
  obtain ⟨k,hk⟩:=span y
  have comm:Commute x y:=by rw [←hn,←hk]; exact ((Commute.refl z).zpow_left n).zpow_right k
  exact WellNestedWordProblem.ShortPowers.related_of_commute no _ _ (infinite_conj g (axis_live live _)) (axis_live live _) (congrArg Subtype.val comm.eq)

theorem direction_preserved (no:¬Nonempty (WNPlane.PlaneEmbedding G)) (cyclic:CyclicEdges a):Preserved a (direction live):=by
  intro g u v eq
  exact (direction_eq live).mpr (related_trans (related_symm (equivariant live no cyclic g u))
    (related_trans (related_conj g ((direction_eq live).mp eq)) (equivariant live no cyclic g v)))

theorem center_stabilizer (no:¬Nonempty (WNPlane.PlaneEmbedding G)) (cyclic:CyclicEdges a) (u:Upper t) :
    WNPlane.FreeFactors.Fix (action a (direction live) (direction_preserved live no cyclic)) (.inr (cylinder t (direction live) u))
      ≤ WNPlane.ShortCoset.commensuratorSubgroup (axis live u) := by
  intro g hg
  have eq:moveCenter a (direction live) g (cylinder t (direction live) u)=cylinder t (direction live) u := Sum.inr.inj hg
  rw [moves_cylinder a _ (direction_preserved live no cyclic)] at eq
  have dir:=congrArg (fun c:Center t (direction live)=>c.val.2) eq
  exact related_symm (related_trans (equivariant live no cyclic g u) ((direction_eq live).mp dir))

#print axioms center_stabilizer
end WellNestedWordProblem.BassSerre.Cylinders
