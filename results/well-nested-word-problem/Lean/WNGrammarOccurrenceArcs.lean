import WNBranchRealVisits
import WNBranchMarkedMass
import WNBranchMarkedTree
import WNPlaneGrammarArcs

namespace WellNestedWordProblem.OrderedBranch.Literal
open WellNestedMCFG WellNestedWordProblem.EndpointArcs WellNestedWordProblem.Geometry WellNestedWordProblem.OrderedBranch.Circular WNPlane.GrammarScreens
attribute [local instance] WNPlane.projectInstance
variable {G T N:Type} [Group G]

theorem actual_arcs {Γ:Grammar T N} (wn:Γ.WellNested) (terminal:T→G) (mark:T→Bool)
    {a:N} {O:Tuple (T⊕ℕ)} (ctx:Branch Γ a O) (r:Tuple T) (der:Γ.Derives a r)
    (unit:eval terminal (render O r)=1) (D:Distance G) (K C:ℕ)
    (arcs:LiteralArcs terminal D K C (Γ.arity a) O r) (base:G) (seen:G×ℕ→Prop)
    (visited:∀i≤(render O r).length,seen (visit terminal base (render O r) ((render O r).map mark) i)) :
    ∃cs:List ((G×ℕ)×(G×ℕ)),cs.length=Γ.arity a ∧
      (∀c∈cs,seen c.1 ∧ seen c.2 ∧ D.d c.1.1 c.2.1≤(Γ.arity a-1)*K+C) ∧
      (MCFG.value (fun t => if mark t then 1 else 0) r.flatten:ℕ)=(cs.map displacement).sum := by
  generalize ar:Γ.arity a=s at arcs ⊢
  cases s with
  | zero => have := Γ.arity_pos a; omega
  | succ n =>
    let pre := (parse O.flatten).front
    let l := (parse O.flatten).afters
    have h := branch_positions wn ctx r
    have len : l.length=n+1 := by simpa [l] using (congrArg List.length h.1).trans (by simp [ar])
    have keys : ∀i:Fin l.length,l[i].1=i.val := h.2.2
    have spell : render O r=spelling r pre l := h.2.1
    rw [spell] at unit visited
    have blue (i:Fin (n+1)) : (exterior O).getD i.val []=gap pre l i.val := by
      unfold exterior
      rw [show ([]:List T)=Prod.snd ((0,[]) : ℕ×List T) from rfl,WNPlane.getD_map]
      exact trailing_get pre l _ (by rw [len]; exact i.isLt)
    let word := spelling r pre l
    let marks := word.map mark
    let lo (i:Fin (n+1)) := low r pre l i.val
    let hi (i:Fin (n+1)) := high r pre l i.val
    let anchor := (visit terminal base word marks (high r pre l 0)).1
    have bound (i:Fin (n+1)) : lo i≤hi i ∧ hi i≤word.length := by
      let j:Fin l.length := ⟨i.val,by rw [len]; exact i.isLt⟩
      have z := positions r pre l j
      dsimp only at z
      rw [keys j] at z
      exact ⟨z.1,z.2.1⟩
    have loc := visits_of_spelling terminal base marks r pre l len keys unit
    have B (i:Fin (n+1)) : blueValues terminal _ O i=eval terminal (gap pre l i.val) := by
      unfold blueValues; rw [blue]; rfl
    obtain ⟨cs,length,edges,sum⟩ := arcs base anchor word marks seen visited lo hi
      (fun i => (bound i).1) (fun i => (bound i).2)
      (fun i => by simpa only [B,redValues,eval] using (loc i).1)
      (fun i => by simpa only [B,redValues,eval] using (loc i).2)
    have eq := marked_mass mark r pre l len (der.arity.trans ar) keys
    exact ⟨cs,length,edges,eq.symm.trans sum⟩

#print axioms actual_arcs
end WellNestedWordProblem.OrderedBranch.Literal
