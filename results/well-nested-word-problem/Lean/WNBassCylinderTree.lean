import WNBassCylinderCoordinates
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {V C:Type} (t:Rooted V) (label:Upper t→C)
def Touches (v:V) (c:Center t label):Prop:=∃u,cylinder t label u=c ∧ atPoint t u v
theorem touches_top (c:Center t label) : Touches t label c.val.1 c:=by
  obtain ⟨u,hu⟩:=c.property
  have same:cylinder t label u=c:=Subtype.ext hu
  obtain ⟨f,con,loc⟩:=first_at t label u (t.parent u.val) (Or.inr rfl)
  exact ⟨f,(unchanged t label con).symm.trans same,(congrArg Prod.fst hu) ▸ loc⟩

theorem touches_cases (v:V) (c:Center t label) : Touches t label v c ↔
    (∃h:v≠t.root,cylinder t label ⟨v,h⟩=c) ∨ c.val.1=v := by
  constructor
  · rintro ⟨e,same,hit⟩
    have key:c.val=(top t label (label e) v,label e) := same ▸ key_at t label e hit
    by_cases root:v=t.root
    · exact Or.inr ((congrArg Prod.fst key).trans (by dsimp only; rw [top,dite_eq_left root]))
    · by_cases col:label ⟨v,root⟩=label e
      · exact Or.inl ⟨root,(same_at t label _ e (Or.inl rfl) hit col).trans same⟩
      · exact Or.inr ((congrArg Prod.fst key).trans (by dsimp only; rw [top,dite_eq_right root,ite_eq_right col]))
  · rintro (⟨h,eq⟩|rfl)
    · exact ⟨⟨v,h⟩,eq,Or.inl rfl⟩
    · exact touches_top t label c

theorem lower_top (u:Upper t) : t.height (cylinder t label u).val.1<t.height u.val:=by
  have le:=top_le t label (label u) (t.parent u.val)
  exact lt_of_le_of_lt le (by have:=t.lower _ u.property; omega)

noncomputable def level (v:V) : ℕ:=by
  classical exact if h:v=t.root then 0 else level (cylinder t label ⟨v,h⟩).val.1+2
termination_by t.height v
decreasing_by exact lower_top t label _

abbrev Node:=V⊕Center t label
noncomputable def parent : Node t label→Node t label
  | .inl v=>by classical exact if h:v=t.root then .inl v else .inr (cylinder t label ⟨v,h⟩)
  | .inr c=>.inl c.val.1
noncomputable def height : Node t label→ℕ:=Sum.elim (level t label) (fun c=>level t label c.val.1+1)
noncomputable def tree : Rooted (Node t label) where
  root:=.inl t.root
  parent:=parent t label
  height:=height t label
  root_zero:=by change level t label t.root=0; rw [level,dite_eq_left rfl]
  zero_root v zero:=by
    classical
    rcases v with x|c
    · change level t label x=0 at zero
      rw [level] at zero
      split at zero
      · congr 1
      · omega
    · change level t label c.val.1+1=0 at zero; omega
  lower v ne:=by
    classical
    rcases v with x|c
    · have nr:x≠t.root:=fun eq=>ne (congrArg Sum.inl eq)
      change height t label (parent t label (.inl x))+1=level t label x
      rw [parent,dite_eq_right nr,level.eq_1 t label x,dite_eq_right nr]; rfl
    · rfl

theorem mixed (v:V) (c:Center t label) : (tree t label).Adj (.inl v) (.inr c) ↔ Touches t label v c:=by
  classical
  rw [touches_cases]; constructor
  · rintro (⟨nr,edge⟩|⟨_,edge⟩)
    · have h:v≠t.root:=fun eq=>nr (congrArg Sum.inl eq)
      change parent t label (.inl v)=.inr c at edge
      rw [parent,dite_eq_right h] at edge
      exact Or.inl ⟨h,Sum.inr.inj edge⟩
    · exact Or.inr (Sum.inl.inj edge)
  · rintro (⟨nr,eq⟩|eq)
    · exact Or.inl ⟨fun h=>nr (Sum.inl.inj h),by change parent t label (.inl v)=_; rw [parent,dite_eq_right nr,eq]⟩
    · exact Or.inr ⟨(by intro eq; cases eq),congrArg Sum.inl eq⟩

theorem bipartite {x y:Node t label} (edge:(tree t label).Adj x y) :
    (∃v c,x=.inl v ∧ y=.inr c) ∨ (∃v c,x=.inr c ∧ y=.inl v) := by
  classical
  rcases x with p|b <;> rcases y with q|c
  · rcases edge with ⟨ne,eq⟩|⟨ne,eq⟩
    · change parent t label (.inl p)=.inl q at eq
      rw [parent,dite_eq_right (fun h=>ne (congrArg Sum.inl h))] at eq; cases eq
    · change parent t label (.inl q)=.inl p at eq
      rw [parent,dite_eq_right (fun h=>ne (congrArg Sum.inl h))] at eq; cases eq
  · exact Or.inl ⟨p,c,rfl,rfl⟩
  · exact Or.inr ⟨q,b,rfl,rfl⟩
  · rcases edge with ⟨_,eq⟩|⟨_,eq⟩ <;> cases eq

#print axioms mixed
end WellNestedWordProblem.BassSerre.Cylinders
