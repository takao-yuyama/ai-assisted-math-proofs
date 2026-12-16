import WNBranchLiteralPositions
import WNPlaneSyllableDifferences
import MullerSchuppLayers

/-! Read each counted ordinary edge of a Cayley path as one marked
letter. The marks remain attached to their actual occurrences. -/
namespace WellNestedWordProblem.OrderedBranch.Marked
open WellNestedWordProblem.Geometry WellNestedWordProblem.EndpointArcs MullerSchupp.Layers
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

def weight (x:T×Bool) : ℕ := if x.2 then 1 else 0
theorem count_marks (w:List (T×Bool)) :
    WellNestedWordProblem.MCFG.value weight w=(w.map Prod.snd).count true := by
  induction w with
  | nil => rfl
  | cons x w ih => rcases x with ⟨t,b⟩; cases b <;> simp [weight,ih,List.count_cons,Nat.add_comm]

private theorem spell (e:T→G) {seen:G×ℕ→Prop} {x:G} {y:G×ℕ}
    (p:WalkIn (CountEdge (Edge e)) seen (x,0) y) :
    ∃w:List (T×Bool),x*((w.map (fun v => e v.1)).prod)=y.1 ∧
      (w.map Prod.snd).count true=y.2 ∧
      ∀i≤w.length,seen (visit (fun v:T×Bool => e v.1) x w (w.map Prod.snd) i) := by
  generalize startEq : (x,(0:ℕ))=a at p
  induction p with
  | nil ok =>
    refine ⟨[],?_,?_,?_⟩
    · simpa using congrArg Prod.fst startEq
    · simpa using congrArg Prod.snd startEq
    · intro i hi
      rw [←startEq] at ok
      simpa [visit,height,MullerSchupp.GrammarDifferences.read] using ok
  | @snoc b c prev step last ih =>
    obtain ⟨w,pos,heightEq,visited⟩ := ih
    obtain ⟨⟨t,edge⟩,flat|up⟩ := step
    all_goals
      first | let bit := false; have mark : c.2=b.2+(if bit then 1 else 0) := by simpa [bit] using flat
            | let bit := true; have mark : c.2=b.2+(if bit then 1 else 0) := by simpa [bit] using up
      let word := w++[(t,bit)]
      have atEnd : x*(word.map (fun v => e v.1)).prod=c.1 := by
        change c.1=b.1*e t at edge
        simp [word,←mul_assoc,pos,edge]
      have ht : (word.map Prod.snd).count true=c.2 := by
        simp [word,List.count_append,List.count_cons,heightEq,mark]
      refine ⟨word,atEnd,ht,?_⟩
      intro i bound
      by_cases before:i≤w.length
      · have wordEq : word.take i=w.take i := List.take_append_of_le_length before
        have marksEq : (word.map Prod.snd).take i=(w.map Prod.snd).take i := by
          simpa only [List.map_take] using congrArg (List.map Prod.snd) wordEq
        simpa only [visit,height,wordEq,marksEq] using visited i before
      · have full : i=word.length := by simp [word] at bound ⊢; omega
        subst i
        have eq : visit (fun v:T×Bool => e v.1) x word (word.map Prod.snd) word.length=c := by
          apply Prod.ext
          · change x*MullerSchupp.GrammarDifferences.read (fun v:T×Bool => e v.1) (word.take word.length)=c.1
            rw [List.take_length,WNPlane.ShortCoset.read_eval]; exact atEnd
          · change ((word.map Prod.snd).take word.length).count true=c.2
            rw [List.take_of_length_le (by simp)]; exact ht
        rw [eq]; exact last

theorem spell_loop (e:T→G) (seen:G×ℕ→Prop) (x:G) (N:ℕ)
    (p:WalkIn (CountEdge (Edge e)) seen (x,0) (x,N)) :
    ∃w:List (T×Bool),MullerSchupp.GrammarDifferences.read e (w.map Prod.fst)=1 ∧
      WellNestedWordProblem.MCFG.value weight w=N ∧
      ∀i≤w.length,seen (visit (fun v:T×Bool => e v.1) x w (w.map Prod.snd) i) := by
  obtain ⟨w,closed,marked,seen⟩ := spell e p
  refine ⟨w,?_,(count_marks w).trans marked,seen⟩
  rw [WNPlane.ShortCoset.read_eval,List.map_map]
  apply mul_left_cancel (a:=x)
  simpa [Function.comp_def] using closed

#print axioms spell_loop
end WellNestedWordProblem.OrderedBranch.Marked
