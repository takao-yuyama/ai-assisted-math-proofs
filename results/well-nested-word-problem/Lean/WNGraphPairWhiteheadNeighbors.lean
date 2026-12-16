import WNGraphPairCyclicReduction
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type}
def joins (a b:Direction E) (z:Turn E) := z=(a,b) ∨ z=(b,a)

private theorem third_dir [Nontrivial E] (a b:Direction E) : ∃d:Direction E,d≠a ∧ d≠b := by
  obtain ⟨j,ne⟩:=exists_ne a.1
  by_cases h:(j,true)=b
  · refine ⟨(j,false),fun eq=>ne (congrArg Prod.fst eq),?_⟩
    rw [←h]; simp
  · exact ⟨(j,true),fun eq=>ne (congrArg Prod.fst eq),h⟩

theorem adjacent_avoiding [Nontrivial E] {w:Multiword I E} (uncut:∀a,ConnectedAfter w a)
    (a b:Direction E) (ne:a≠b) : ∃c,c≠a ∧ c≠b ∧ ∃i,∃z∈ring (w i),joins a c z := by
  classical
  let color (d:Direction E):=decide (d=a)
  have varied:∃u,u≠b ∧ color u≠color (opposite b) := by
    by_cases h:opposite b=a
    · obtain ⟨v,vn,vb⟩:=third_dir a b
      exact ⟨v,vb,by simp [color,h,vn]⟩
    · exact ⟨a,ne,by simp [color,h]⟩
  obtain ⟨i,z,hz,hb,kb,diff⟩:=uncut b color varied
  rcases z with ⟨j,k⟩
  change color j≠color k at diff
  by_cases eq:j=a
  · have kn:k≠a := fun e=>diff (eq.trans e.symm ▸ rfl)
    exact ⟨k,kn,kb,i,(j,k),hz,Or.inl (by rw [eq])⟩
  · have ke:k=a := by by_contra h; simp [color,eq,h] at diff
    exact ⟨j,eq,hb,i,(j,k),hz,Or.inr (by rw [ke])⟩

theorem two_neighbors [Nontrivial E] {w:Multiword I E} (uncut:∀a,ConnectedAfter w a) (a:Direction E) :
    ∃b c,b≠c ∧ (∃i,∃z∈ring (w i),joins a b z) ∧ (∃i,∃z∈ring (w i),joins a c z) := by
  obtain ⟨b,ba,_,ib⟩:=adjacent_avoiding uncut a (opposite a) (opposite_ne a).symm
  obtain ⟨c,_,cb,ic⟩:=adjacent_avoiding uncut a b ba.symm
  exact ⟨b,c,cb.symm,ib,ic⟩

theorem all_germs {w:Multiword I E} (full:FullSupport w) :
    Function.Surjective (turnGerm (cyclicNext w) (cyclicDir w)) := by
  rintro ⟨j,b⟩
  obtain ⟨i,d,hd,gen⟩:=full j
  obtain ⟨k,hk⟩:=List.mem_iff_get.mp hd
  let t:Tag w:=⟨i,k⟩
  have eq:cyclicDir w t=d := hk
  rcases d with ⟨v,c⟩
  change v=j at gen; subst v
  cases b <;> cases c
  · exact ⟨(t,true),eq⟩
  · exact ⟨(cyclicNext w t,false),by simp [turnGerm,eq,opposite]⟩
  · exact ⟨(cyclicNext w t,false),by simp [turnGerm,eq,opposite]⟩
  · exact ⟨(t,true),eq⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.two_neighbors
