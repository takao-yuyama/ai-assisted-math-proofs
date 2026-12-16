import WNGraphPairSparseCuts
import WNGraphPairMixedAmalgam

namespace WellNestedWordProblem.GraphPair.Whitehead
open Monoid
variable {I E:Type} [Fintype I]

def sideColor (c:Direction E→Bool) (e:E) := c (e,true)

private theorem on_colour (c:Direction E→Bool) (inv:∀d,c (opposite d)=c d) (d:Direction E) :
    sideColor c d.1=c d := by
  obtain ⟨e,s⟩:=d
  cases s with
  | false => exact inv (e,false)
  | true => rfl

private theorem placed (c:Direction E→Bool) (inv:∀d,c (opposite d)=c d) {b:Bool}
    {u:List (Direction E)} (h:oneColor c b u) :
    decomposition (sideColor c) (eval u)∈factor (sideColor c) b :=
  side_mem _ b u (fun d hd=>(on_colour c inv d).trans (h d hd))

/-- An inverse-invariant two-edge cut makes all but one peripheral
conjugacy class elliptic in the free product defined by the cut. The
remaining peripheral class is a product of one syllable on each side. -/
theorem cut_factors (w:Multiword I E) (c:Direction E→Bool)
    (inv:∀d,c (opposite d)=c d) (small:cutSize w c≤2) :
    let b:=sideColor c
    ∃u:FreeGroup (Side b true),∃v:FreeGroup (Side b false),
    ∀i,∃g:Factors b, g⁻¹*decomposition b (eval (w i))*g∈Coprod.inl.range ∨
      g⁻¹*decomposition b (eval (w i))*g∈Coprod.inr.range ∨
      g⁻¹*decomposition b (eval (w i))*g=Coprod.inl u*Coprod.inr v := by
  classical
  let b:=sideColor c
  let φ:=decomposition b
  have plain (i:I) (h:changes c (w i)=0) :
      φ (eval (w i))∈Coprod.inl.range ∨ φ (eval (w i))∈Coprod.inr.range := by
    obtain ⟨s,hs⟩:=uniform_of_zero c inv (w i) h
    have inside:=placed c inv hs
    cases s
    · exact Or.inr inside
    · exact Or.inl inside
  by_cases mixed:∃i,changes c (w i)≠0
  · obtain ⟨i,hi⟩:=mixed
    have each:changes c (w i)≤2:=(Finset.single_le_sum (fun k _=>Nat.zero_le (changes c (w k))) (Finset.mem_univ i)).trans small
    obtain ⟨s,l,r,hl,hr,g,eq⟩:=two_blocks c inv (w i) each
    have mixedRow:∃u:FreeGroup (Side b true),∃v:FreeGroup (Side b false),∃h:Factors b,
        h⁻¹*φ (eval (w i))*h=Coprod.inl u*Coprod.inr v := by
      have mapped:=congrArg φ eq
      simp only [eval_append,map_mul,map_inv] at mapped
      cases s with
      | true =>
        obtain ⟨u,hu⟩:=placed c inv hl
        obtain ⟨v,hv⟩:=placed c inv hr
        exact ⟨u,v,φ g,mapped.symm.trans (congrArg₂ _ hu.symm hv.symm)⟩
      | false =>
        obtain ⟨v,hv⟩:=placed c inv hl
        obtain ⟨u,hu⟩:=placed c inv hr
        refine ⟨u,v,φ g*φ (eval l),?_⟩
        calc
          _ = (φ (eval l))⁻¹*((φ g)⁻¹*φ (eval (w i))*φ g)*φ (eval l) := by group
          _ = _ := by rw [←mapped,hu,hv]; group; rfl
    obtain ⟨u,v,g,hg⟩:=mixedRow
    refine ⟨u,v,fun j=>?_⟩
    by_cases same:j=i
    · subst j; exact ⟨g,Or.inr (Or.inr hg)⟩
    have zero:changes c (w j)=0 := by
      by_contra hj
      have two:=Finset.sum_le_sum_of_subset_of_nonneg (s:={j,i}) (t:=Finset.univ) (by simp)
        (f:=fun z=>changes c (w z)) (fun z _ _=>Nat.zero_le _)
      simp [same] at two
      have ev1:=even_changes c inv (w i); have ev2:=even_changes c inv (w j)
      dsimp [cutSize] at small
      omega
    rcases plain j zero with h|h
    · exact ⟨1,Or.inl (by simpa using h)⟩
    · exact ⟨1,Or.inr (Or.inl (by simpa using h))⟩
  · refine ⟨1,1,fun i=>?_⟩
    rcases plain i (not_ne_iff.mp (fun ne=>mixed ⟨i,ne⟩)) with h|h
    · exact ⟨1,Or.inl (by simpa using h)⟩
    · exact ⟨1,Or.inr (Or.inl (by simpa using h))⟩

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.cut_factors
