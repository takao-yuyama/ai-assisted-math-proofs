import WNSiblingGap

/-! Ordered blocks of simultaneously changing children in one of the
two marked rows. No two different children may form an A,B,A pattern
among the children having slots in both rows. -/
namespace WellNestedWordProblem.TwoRowBlocks
variable {A I : Type}

def Separated (tag : A→Option I) (l : List A) : Prop :=
  ∀a b,a≠b → ¬[some a,some b,some a].Sublist (l.map tag)

theorem Separated.sublist {tag : A→Option I} {l t : List A} (h : Separated tag l) (sub : t.Sublist l) :
    Separated tag t := fun a b ne bad => h a b ne (bad.trans (sub.map tag))

theorem first_failure (P : A→Prop) (l : List A) :
    (∀x∈l,P x) ∨ ∃ pre x post,l=pre++x::post ∧ (∀t∈pre,P t) ∧ ¬P x := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · rcases ih with all|⟨u,x,v,eq,earlier,failed⟩
      · left; simpa using And.intro h all
      · exact Or.inr ⟨a::u,x,v,by rw [eq];rfl,by simpa using And.intro h earlier,failed⟩
    · exact Or.inr ⟨[],a,l,rfl,by simp,h⟩

theorem first_block (tag : A→Option I) (x : A) (l : List A) {a : I} (first : tag x=some a)
    (sep : Separated tag (x::l)) :
    ∃pre tail,l=pre++tail ∧ (∀t∈x::pre,tag t=none ∨ tag t=some a) ∧ ∀t∈tail,tag t≠some a := by
  classical
  let ok (t : A) := tag t=none ∨ tag t=some a
  rcases first_failure ok l with all|⟨p,b,q,eq,before,bad⟩
  · exact ⟨l,[],by simp,by simpa [ok,first] using all,by simp⟩
  · obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (fun no => bad (Or.inl no))
    have ne : a≠j := fun e => bad (Or.inr (hj.trans (congrArg some e.symm)))
    refine ⟨p,b::q,eq,by simpa [ok,first] using before,?_⟩
    intro t ht hit
    rcases List.mem_cons.mp ht with rfl|later
    · exact ne (Option.some.inj (hit.symm.trans hj))
    · have late : [some a].Sublist (q.map tag) := List.singleton_sublist.mpr (List.mem_map.mpr ⟨t,later,hit⟩)
      have pair : [some j,some a].Sublist ((b::q).map tag) := by rw [List.map_cons,hj]; exact .cons_cons _ late
      apply sep a j ne
      rw [eq,List.map_cons,first,List.map_append]
      exact .cons_cons _ (pair.trans (List.sublist_append_right _ _))

theorem separation_of_two_rows (tag : A→Option I) (u v : List A)
    (cross : ∀a b,a≠b → ¬[some a,some b,some a,some b].Sublist ((u++v).map tag))
    (both : ∀b,some b∈u.map tag → some b∈v.map tag) : Separated tag u := by
  intro a b ne aba
  have bIn : some b∈u.map tag := aba.subset (by simp)
  have inV := List.singleton_sublist.mpr (both b bIn)
  apply cross a b ne
  rw [List.map_append]
  exact aba.append inV

#print axioms first_block
#print axioms separation_of_two_rows
end WellNestedWordProblem.TwoRowBlocks
