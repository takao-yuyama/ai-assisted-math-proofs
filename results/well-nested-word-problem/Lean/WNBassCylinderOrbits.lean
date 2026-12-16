import WNBassCylinderAction
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
attribute [local instance] WNPlane.projectInstance
variable {G V C:Type} [Group G] {t:Rooted V} (a:Action G V t) (label:Upper t→C) (pres:Preserved a label)
theorem finite_vertices (vs:FiniteOrbits a) (es:FiniteEdgeOrbits a) : FiniteOrbits (action a label pres):=by
  obtain ⟨xs,hx⟩:=vs
  obtain ⟨us,hu⟩:=es
  refine ⟨xs.map Sum.inl++us.map (fun u=>Sum.inr (cylinder t label u)),?_⟩
  rintro (v|c)
  · obtain ⟨w,mem,g,eq⟩:=hx v
    exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem mem),g,congrArg Sum.inl eq⟩
  · obtain ⟨u,eq⟩:=c.property
    obtain ⟨s,mem,g,rfl⟩:=hu u
    exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem mem),g,congrArg Sum.inr ((moves_cylinder a label pres g s).trans (Subtype.ext eq))⟩

variable (t) in
def tip (u:Upper t) (b:Bool):V:=if b then u.val else t.parent u.val
variable (t) in
theorem tip_at (u:Upper t) (b:Bool):atPoint t u (tip t u b):=by cases b <;> simp [tip,atPoint]
theorem seam_adj (u:Upper t) (b:Bool):(tree t label).Adj (.inl (tip t u b)) (.inr (cylinder t label u)) :=
  (mixed t label ..).mpr ⟨u,rfl,tip_at t u b⟩
noncomputable def seam (u:Upper t) (b:Bool):Upper (tree t label):=(endpoints _ (seam_adj label u b)).choose
theorem seam_ends (u:Upper t) (b:Bool):Ends (tree t label) (seam label u b) (.inl (tip t u b)) (.inr (cylinder t label u)) :=
  (endpoints _ (seam_adj label u b)).choose_spec

theorem pull_tip (g:G) (s:Upper t) (v:V) (hit:atPoint t (moveEdge a g s) v):∃b,a.act g (tip t s b)=v:=by
  rcases hit with rfl|rfl <;> rcases moveEdge_spec a g s with ⟨one,two⟩|⟨one,two⟩
  · exact ⟨true,one.symm⟩
  · exact ⟨false,one.symm⟩
  · exact ⟨false,two.symm⟩
  · exact ⟨true,two.symm⟩

theorem finite_edges (es:FiniteEdgeOrbits a) : FiniteEdgeOrbits (action a label pres):=by
  obtain ⟨us,cover⟩:=es
  refine ⟨us.flatMap (fun s=>[seam label s false,seam label s true]),fun w=>?_⟩
  let x:=w.val
  let y:=(tree t label).parent w.val
  have between:(tree t label).Adj x y:=Or.inl ⟨w.property,rfl⟩
  obtain ⟨v,c,hxy,wh⟩:∃v c,Touches t label v c ∧ Ends (tree t label) w (.inl v) (.inr c):=by
    rcases bipartite t label between with ⟨v,c,l,r⟩|⟨v,c,l,r⟩
    · exact ⟨v,c,(mixed t label ..).mp (l ▸ r ▸ between),Or.inl ⟨l,r⟩⟩
    · exact ⟨v,c,(mixed t label ..).mp (l ▸ r ▸ between.symm),Or.inr ⟨l,r⟩⟩
  obtain ⟨e,rfl,ev⟩:=hxy
  obtain ⟨s,mem,g,rfl⟩:=cover e
  obtain ⟨b,hb⟩:=pull_tip a g s v ev
  refine ⟨_,List.mem_flatMap.mpr ⟨s,mem,show seam label s b∈[_,_] by cases b <;> simp⟩,g,?_⟩
  apply ends_unique _ _ wh
  have endpoints':=move_ends (action a label pres) g (seam_ends label s b)
  change Ends (tree t label) _ (.inl (a.act g (tip t s b))) (.inr (moveCenter a label g (cylinder t label s))) at endpoints'
  rwa [hb,moves_cylinder a label pres] at endpoints'

#print axioms finite_vertices
#print axioms finite_edges
end WellNestedWordProblem.BassSerre.Cylinders
