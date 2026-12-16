import WNBassPrunedTree
namespace WellNestedWordProblem.BassSerre.Pruning
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} (a:Action G V t) (keep:Set V)
variable (occupied:keep.Nonempty) (drop:∀v,v∉keep→Terminal t v)
def Stable:=∀(g:G) (v:V),v∈keep→a.act g v∈keep
variable (inv:Stable a keep)
noncomputable def action : Action G keep (tree keep occupied drop) where
  act g v:=⟨a.act g v.val,inv _ _ v.property⟩
  unit v:=Subtype.ext (a.unit v.val)
  mul g h v:=Subtype.ext (a.mul g h v.val)
  edge g {_ _} h:=(adj keep occupied drop ..).mpr (a.edge g ((adj keep occupied drop ..).mp h))
local notation "A" => action a keep occupied drop inv
local notation "o" => bottom (t:=t) keep occupied
include inv in
theorem back (g:G) (v:V) (m:a.act g v∈keep):v∈keep:=by
  have h:=inv g⁻¹ _ m
  rwa [←act_mul,inv_mul_cancel,show a.act 1 _=_ from a.unit _] at h

theorem finite_vertices (finite:FiniteOrbits a) : FiniteOrbits A:=by
  classical
  obtain ⟨vs,cover⟩:=finite
  refine ⟨vs.filterMap (fun v=>if h:v∈keep then some ⟨v,h⟩ else none),fun v=>?_⟩
  obtain ⟨s,mem,g,eq⟩:=cover v.val
  have good:=back a keep inv g s (eq.symm ▸ v.property)
  exact ⟨⟨s,good⟩,List.mem_filterMap.mpr ⟨s,mem,by simp [good]⟩,g,Subtype.ext eq⟩

def upper (e:Upper (tree keep occupied drop)):Upper t:=⟨e.val.val,old_root keep occupied e.property⟩
theorem parent_coe (e:Upper (tree keep occupied drop)) : ((tree keep occupied drop).parent e.val).val=t.parent e.val.val:=by
  classical
  change (parent keep occupied drop e.val).val=_
  have ne:e.val≠o:=e.property
  rw [parent,dite_eq_right ne]
theorem moves (g:G) (e:Upper (tree keep occupied drop)) : upper keep occupied drop (moveEdge A g e)=moveEdge a g (upper keep occupied drop e):=by
  apply ends_unique t _ (moveEdge_spec a g (upper keep occupied drop e))
  have coe (z:keep):((A).act g z).val=a.act g z.val:=rfl
  have eq:=moveEdge_spec A g e
  rcases eq with ⟨l,r⟩|⟨l,r⟩
  · left
    exact ⟨congrArg Subtype.val l,by simpa only [upper,coe,parent_coe] using congrArg Subtype.val r⟩
  · right
    exact ⟨by simpa only [upper,coe,parent_coe] using congrArg Subtype.val l,by simpa only [upper,coe,parent_coe] using congrArg Subtype.val r⟩

theorem finite_edges (finite:FiniteEdgeOrbits a) : FiniteEdgeOrbits A:=by
  classical
  obtain ⟨es,cover⟩:=finite
  let lifts (e:Upper t):Prop:=∃w:Upper (tree keep occupied drop),upper keep occupied drop w=e
  refine ⟨es.filterMap (fun e=>if h:lifts e then some h.choose else none),fun w=>?_⟩
  obtain ⟨s,mem,g,eq⟩:=cover (upper keep occupied drop w)
  have inverse:moveEdge a g⁻¹ (upper keep occupied drop w)=s:=by
    rw [←eq,←moveEdge_mul,show MullerSchupp.GroupComparisons.GroupLaw.mul g⁻¹ g=1 from inv_mul_cancel g,show moveEdge a 1 _=_ from moveEdge_one a _]
  have lifted:lifts s:=⟨moveEdge A g⁻¹ w,(moves a keep occupied drop inv g⁻¹ w).trans inverse⟩
  refine ⟨lifted.choose,List.mem_filterMap.mpr ⟨s,mem,by simp [lifted]⟩,g,?_⟩
  have embed:= (moves a keep occupied drop inv g lifted.choose).trans ((congrArg (moveEdge a g) lifted.choose_spec).trans eq)
  exact Subtype.ext (Subtype.ext (congrArg (fun s:Upper t=>s.val) embed))

theorem no_flip (no:NoInversion a): NoInversion A:=by
  intro g x y h l r
  exact no g _ _ ((adj keep occupied drop ..).mp h) (congrArg Subtype.val l) (congrArg Subtype.val r)
theorem no_point (nf:¬∃v,∀g,a.act g v=v):¬∃v,∀g,(A).act g v=v:=by
  rintro ⟨x,h⟩
  exact nf ⟨x.val,fun g=>congrArg Subtype.val (h g)⟩
#print axioms finite_edges
end WellNestedWordProblem.BassSerre.Pruning
