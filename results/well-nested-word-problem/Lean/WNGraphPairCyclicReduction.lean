import WNGraphPairCyclicTags
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type}

/-- Shortening just one boundary component, up to conjugacy, contradicts
minimality of the whole marked multiword. -/
theorem row_minimal [Fintype I] {w:Multiword I E} (min:Minimal w) (i:I)
    (v:List (Direction E)) (g:FreeGroup E) (eq:eval v=g⁻¹*eval (w i)*g) : (w i).length≤v.length := by
  classical
  let u:=Function.update w i v
  have rep:Represents w u := by
    refine ⟨MulEquiv.refl _,fun j=>?_⟩
    by_cases e:j=i
    · subst j; exact ⟨g,by simpa [u] using eq⟩
    · exact ⟨1,by simp [u,e]⟩
  have le:=min u rep
  unfold size at le
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ _ (Finset.mem_univ i)] at le
  have same : ∑j∈Finset.univ.erase i,(u j).length=∑j∈Finset.univ.erase i,(w j).length :=
    Finset.sum_congr rfl (fun j hj=>by simp [u,(Finset.mem_erase.mp hj).1])
  rw [same] at le
  simpa [u] using le

private theorem diagonal (first p:Direction E) (l:List (Direction E)) (z:Turn E) (hz:z∈chain first p l) (eq:z.1=z.2) :
    (∃a pre post,p::l=pre++a::opposite a::post) ∨ (∃u,p::l=u++[opposite first]) := by
  induction l generalizing p with
  | nil =>
    have h:z=(opposite p,first) := by simpa [chain] using hz
    subst z
    refine Or.inr ⟨[],?_⟩
    change opposite p=first at eq
    rw [←eq,opposite_twice]; rfl
  | cons t ts ih =>
    rcases List.mem_cons.mp hz with atStart|inside
    · subst z
      exact Or.inl ⟨p,[],ts,by change opposite p=t at eq; rw [eq]; rfl⟩
    · rcases ih t inside with ⟨a,l,r,h⟩|⟨l,h⟩
      · exact Or.inl ⟨a,p::l,r,congrArg (List.cons p) h⟩
      · exact Or.inr ⟨p::l,congrArg (List.cons p) h⟩

/-- A cyclically consecutive inverse pair gives a strictly shorter
representative, including when it straddles the end of the written word. -/
theorem immersed [Fintype I] {w:Multiword I E} (min:Minimal w) (i:I) (z:Turn E) (hz:z∈ring (w i)) :
    z.1≠z.2 := by
  intro eq
  cases hw:w i with
  | nil => simp [hw,ring] at hz
  | cons x xs =>
    rw [hw] at hz
    rcases diagonal x x xs z hz eq with ⟨a,pre,post,short⟩|⟨u,short⟩
    · have val : eval (pre++post)=1⁻¹*eval (w i)*1 := by
        rw [hw,short]
        simp
      have le:=row_minimal min i _ 1 val
      simp [hw,short] at le
    · cases u with
      | nil =>
        have h:=List.cons.inj short
        exact opposite_ne x h.1.symm
      | cons b bs =>
        obtain ⟨rfl,hs⟩:=List.cons.inj short
        have val : eval bs=(letter x)⁻¹*eval (w i)*(letter x) := by
          rw [hw,hs]
          simp [eval,mul_assoc]
        have le:=row_minimal min i bs _ val
        simp [hw,hs] at le

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.immersed
