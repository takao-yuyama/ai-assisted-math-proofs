import WNGraphPairTurnCounts
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type}

def ConnectedTurns (w:Multiword I E) := ∀s:Direction E→Bool,(∃u,s u=true) → (∃v,s v=false) →
  ∃i,∃z∈ring (w i),s z.1≠s z.2

/-- The inverse direction provides a basepoint in the punctured graph.
Every nonconstant bipartition of the remaining directions is crossed by
a turn avoiding the deleted direction at both endpoints. -/
def ConnectedAfter (w:Multiword I E) (a:Direction E) :=
  ∀c:Direction E→Bool,(∃u,u≠a ∧ c u≠c (opposite a)) →
    ∃i,∃z∈ring (w i),z.1≠a ∧ z.2≠a ∧ c z.1≠c z.2

theorem opposite_ne (a:Direction E) : opposite a≠a := by rcases a with ⟨i,b⟩; cases b <;> simp [opposite]

/-- A minimal multiword with connected Whitehead graph has no cut
vertex. The proof applies the actual free-group automorphism at the
deleted direction. -/
theorem no_cut_vertex [Fintype I] [DecidableEq E] {w:Multiword I E} (min:Minimal w)
    (connected:ConnectedTurns w) (a:Direction E) : ConnectedAfter w a := by
  classical
  intro c varies
  obtain ⟨u,ua,uc⟩:=varies
  by_contra missing
  have off (i:I) (z:Turn E) (hz:z∈ring (w i)) (l:z.1≠a) (r:z.2≠a) : c z.1=c z.2 :=
    by_contra fun h=>missing ⟨i,z,hz,l,r,h⟩
  let main (y:Direction E) := decide (c y≠c (opposite a))
  let s (y:Direction E) := if y=a then true else main y
  let k (y:Direction E) := if y=a then false else main y
  have onlyAt (i:I) (z:Turn E) (hz:z∈ring (w i)) : crosses s z ≤ incidence a z := by
    by_cases l:z.1=a <;> by_cases r:z.2=a
    · simp [crosses,incidence,lamp,l,r]
    · simp [crosses,incidence,lamp,l,r]; split <;> omega
    · simp [crosses,incidence,lamp,l,r]; split <;> omega
    · have eq:=off i z hz l r
      simp [crosses,incidence,lamp,l,r,s,main,eq]
  have tight:=tight_at_pivot min s a (by simp [s]) (by simp [s,main,opposite_ne]) onlyAt
  obtain ⟨i,z,hz,crossing⟩:=connected k ⟨u,by simp [k,ua,main,uc]⟩ ⟨a,by simp [k]⟩
  have eq:=tight i z hz
  apply crossing
  by_cases l:z.1=a <;> by_cases r:z.2=a
  · simp [l,r]
  · cases h:main z.2 <;> simp_all [k,s,crosses,incidence,lamp]
  · cases h:main z.1 <;> simp_all [k,s,crosses,incidence,lamp]
  · simp [k,l,r,main,off i z hz l r]

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.no_cut_vertex
