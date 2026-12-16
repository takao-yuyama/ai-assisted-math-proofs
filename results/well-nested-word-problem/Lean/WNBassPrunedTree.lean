import WNBassGeometricPorts
namespace WellNestedWordProblem.BassSerre.Pruning
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
variable {V:Type} {t:Rooted V}
def Terminal (t:Rooted V) (v:V):Prop:=∀x y,t.Adj v x→t.Adj v y→x=y
variable (keep:Set V) (occupied:keep.Nonempty) (drop:∀v,v∉keep→Terminal t v)

include occupied in
theorem bottom_exists : ∃x:keep,∀y:keep,t.height x.val≤t.height y.val:=by
  classical
  obtain ⟨v,hv⟩:=occupied
  have ex:∃n:ℕ,∃x:keep,t.height x.val=n:=⟨_,⟨v,hv⟩,rfl⟩
  obtain ⟨x,hx⟩:=Nat.find_spec ex
  exact ⟨x,fun y=>hx ▸ Nat.find_min' ex ⟨y,rfl⟩⟩
noncomputable def bottom:= (bottom_exists (t:=t) keep occupied).choose
theorem lowest (v:keep) : t.height (bottom (t:=t) keep occupied).val≤t.height v.val:=
  (bottom_exists keep occupied).choose_spec v
local notation "o" => bottom (t:=t) keep occupied

include drop in
theorem parent_out {v:V} (ne:v≠t.root) (bad:t.parent v∉keep) : t.parent v=t.root:=by
  by_contra nr
  have eq:=drop _ bad v (t.parent (t.parent v)) (Or.inr ⟨ne,rfl⟩) (Or.inl ⟨nr,rfl⟩)
  have l:=t.lower v ne
  have h:=t.lower (t.parent v) nr
  rw [←eq] at h; omega

theorem bottom_out (nr:(bottom (t:=t) keep occupied).val≠t.root):t.parent (bottom (t:=t) keep occupied).val∉keep:=by
  intro h
  have le:=lowest (t:=t) keep occupied ⟨_,h⟩
  change t.height (bottom (t:=t) keep occupied).val≤t.height (t.parent (bottom (t:=t) keep occupied).val) at le
  have lt:=t.lower (bottom (t:=t) keep occupied).val nr; omega
theorem old_root {v:keep} (ne:v≠o):v.val≠t.root:=by
  intro eq; have le:=lowest (t:=t) keep occupied v
  rw [eq,t.root_zero] at le
  exact ne (Subtype.ext (eq.trans (t.zero_root _ (Nat.eq_zero_of_le_zero le)).symm))

include drop in
theorem parent_in {v:keep} (ne:v≠o):t.parent v.val∈keep:=by
  by_contra bad
  have nr:=old_root keep occupied ne
  have eq:=parent_out keep drop nr bad
  have root_out:t.root∉keep:=eq ▸ bad
  have ob:(bottom (t:=t) keep occupied).val≠t.root:=fun h=>root_out (h ▸ (bottom (t:=t) keep occupied).property)
  have eq':t.parent (bottom (t:=t) keep occupied).val=t.root:=parent_out keep drop ob (bottom_out keep occupied ob)
  exact ne (Subtype.ext (drop _ root_out _ _ (Or.inr ⟨nr,eq⟩) (Or.inr ⟨ob,eq'⟩)))

noncomputable def parent (v:keep):keep:=by
  classical exact if h:v=o then o else ⟨t.parent v.val,parent_in keep occupied drop h⟩
noncomputable def tree : Rooted keep where
  root:=o
  parent:=parent keep occupied drop
  height v:=t.height v.val-t.height (bottom (t:=t) keep occupied).val
  root_zero:=Nat.sub_self _
  zero_root v h:=by
    by_contra ne
    have hp:=parent_in keep occupied drop ne
    have le:=lowest (t:=t) keep occupied ⟨_,hp⟩
    change t.height (bottom (t:=t) keep occupied).val≤t.height (t.parent v.val) at le
    have down:=t.lower v.val (old_root keep occupied ne)
    omega
  lower v ne:=by
    have le:=lowest (t:=t) keep occupied ⟨_,parent_in keep occupied drop ne⟩
    change t.height (bottom (t:=t) keep occupied).val≤t.height (t.parent v.val) at le
    have down:=t.lower v.val (old_root keep occupied ne)
    simp only [parent,dite_eq_right ne]; omega

theorem adj (x y:keep) : (tree keep occupied drop).Adj x y ↔ t.Adj x.val y.val:=by
  classical
  have half (x y:keep) (nr:x.val≠t.root) (eq:t.parent x.val=y.val) : x≠o ∧ parent keep occupied drop x=y:=by
    have ne:x≠o:=by
      rintro rfl
      exact bottom_out keep occupied nr (eq.symm ▸ y.property)
    exact ⟨ne,by apply Subtype.ext; simp only [parent,dite_eq_right ne]; exact eq⟩
  constructor
  · rintro (⟨ne,eq⟩|⟨ne,eq⟩)
    · change x≠o at ne
      exact Or.inl ⟨old_root keep occupied ne,by simpa only [tree,parent,dite_eq_right ne] using congrArg Subtype.val eq⟩
    · change y≠o at ne
      exact Or.inr ⟨old_root keep occupied ne,by simpa only [tree,parent,dite_eq_right ne] using congrArg Subtype.val eq⟩
  · rintro (⟨ne,eq⟩|⟨ne,eq⟩)
    · exact Or.inl (half x y ne eq)
    · exact Or.inr (half y x ne eq)

#print axioms adj
end WellNestedWordProblem.BassSerre.Pruning
