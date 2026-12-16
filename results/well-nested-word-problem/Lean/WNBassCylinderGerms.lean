import WNBassCylinderStabilizers
import WNBassPrunedTree
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open MullerSchupp.ParentCosets (InfiniteOrder Related related_trans related_symm)
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
variable (live:LiveEdges a) (cyclic:CyclicEdges a)
variable (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
local notation "A" => cylinderAction live cyclic m wp
local notation "D" => tree t (direction live)

theorem axis_at {u:Upper t} {v:V} (hit:atPoint t u v):axis live u∈Fix a v:=by
  rcases hit with rfl|rfl
  · exact (axis_ends live u).1
  · exact (axis_ends live u).2

theorem abelian_terminal (no:¬Nonempty (WNPlane.PlaneEmbedding G)) (v:V) (ab:IsMulCommutative (Fix a v)) :
    Pruning.Terminal D (.inl v):=by
  rintro (x|c) (y|e) hx hy
  · rcases bipartite _ _ hx with ⟨_,_,_,h⟩|⟨_,_,h,_⟩ <;> cases h
  · rcases bipartite _ _ hx with ⟨_,_,_,h⟩|⟨_,_,h,_⟩ <;> cases h
  · rcases bipartite _ _ hy with ⟨_,_,_,h⟩|⟨_,_,h,_⟩ <;> cases h
  · obtain ⟨f,rfl,fv⟩:=(mixed _ _ ..).mp hx
    obtain ⟨g,rfl,gv⟩:=(mixed _ _ ..).mp hy
    have comm:=isMulCommutative_iff.mp ab (⟨axis live f,axis_at live fv⟩:Fix a v) (⟨axis live g,axis_at live gv⟩:Fix a v)
    have rel:=WellNestedWordProblem.ShortPowers.related_of_commute no _ _ (axis_live live f) (axis_live live g) (congrArg Subtype.val comm)
    exact congrArg Sum.inr (same_at t _ f g fv gv ((direction_eq live).mpr rel))

theorem no_point (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G) (nf:¬∃v,∀g,a.act g v=v):¬∃v,∀g,(A).act g v=v:=by
  rintro ⟨v,h⟩
  rcases v with x|c
  · exact nf ⟨x,fun g=>Sum.inl.inj (h g)⟩
  · let K:=Fix A (.inr c)
    let _ : IsCyclic K:=center_cyclic live cyclic m wp tf c
    let _ : IsCyclic G:=isCyclic_of_surjective K.subtype (fun g=>⟨⟨g,h g⟩,rfl⟩)
    exact bad (WNPlane.virtually_free_of_vc G)

theorem distinct (tf:∀x:G,IsOfFinOrder x→x=1) {v:V} {c e:Center t (direction live)}
    (hc:Touches t (direction live) v c) (he:Touches t (direction live) v e) (ne:c≠e) :
    Fix A (.inr c) ⊓ Fix A (.inr e)=⊥:=by
  apply bot_unique
  rintro x ⟨xc,xe⟩
  by_contra bad
  have inf:InfiniteOrder x:=(WNPlane.MapDirections.infinite_iff x).mpr (fun h=>bad ((Subgroup.mem_bot).mpr (tf _ h)))
  obtain ⟨f,rfl,ft⟩:=hc
  obtain ⟨g,rfl,gt⟩:=he
  have common (u:Upper t) (inside:x∈Fix A (.inr (cylinder t (direction live) u))):Related (axis live u) x:=by
    let K:=Fix A (.inr (cylinder t (direction live) u))
    let _ : IsCyclic K:=center_cyclic live cyclic m wp tf _
    let _ : CommGroup K:=IsCyclic.commGroup
    let z:K:=⟨axis live u,congrArg Sum.inr (rim_fixes_center live cyclic (WNPlane.no_plane m wp) u (axis_ends live u))⟩
    let y:K:=⟨x,inside⟩
    exact WellNestedWordProblem.ShortPowers.related_of_commute (WNPlane.no_plane m wp) _ _ (axis_live live _) inf (congrArg Subtype.val (mul_comm z y))
  exact ne (same_at t _ f g ft gt ((direction_eq live).mpr (related_trans (common f xc) (related_symm (common g xe)))))

#print axioms abelian_terminal
#print axioms no_point
#print axioms distinct
end WellNestedWordProblem.BassSerre.Cylinders
