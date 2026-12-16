import WNTwoRowCircularOrder
import WNBranchGraph

namespace WellNestedWordProblem.OrderedBranch.TwoRows
open WellNestedMCFG WellNestedWordProblem.TwoRowBlocks
open WNPlane.Contexts (block plug)
variable {T N G:Type} [Group G]

def Rows.focus (r:Rows T) (p:Rule T N) (args:List (Tuple T)) (i:ℕ) : Rows T :=
  ⟨(expand p r.u).flatMap (emit i args),(expand p r.v).flatMap (emit i args)⟩

def componentIndex (i:ℕ) : Symbol T→Option ℕ
  | .inl _ => none
  | .inr (k,j) => if k=i then some j else none

private theorem focus_slots (args:List (Tuple T)) (i:ℕ) (w:List (Symbol T)) :
    (w.flatMap (emit i args)).filterMap Sum.getRight?=w.filterMap (componentIndex i) := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s with
    | inl t => exact ih
    | inr q =>
      rcases q with ⟨k,j⟩
      by_cases eq:k=i <;> simp [emit,componentIndex,eq,ih,WellNestedWordProblem.OrderedBranch.expand,List.filterMap_map,Function.comp_def]

private theorem components (w:List (Symbol T)) (i:ℕ) :
    w.filterMap (componentIndex i)=((w.filterMap Sum.getRight?).filter (fun z => z.1==i)).map Prod.snd := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s with
    | inl t => exact ih
    | inr q => rcases q with ⟨k,j⟩; by_cases e:k=i <;> simp [componentIndex,Sum.getRight?,e,ih,List.filterMap_cons]

theorem focus_order {Γ:Grammar T N} (wn:Γ.WellNested) (p:Rule T N) (hp:p∈Γ.rules)
    (r:Rows T) (ord:r.Ordered (Γ.arity p.head)) (args:List (Tuple T)) (i:Fin p.body.length) :
    (r.focus p args i.val).Ordered (Γ.arity p.body[i]) := by
  unfold Rows.Ordered Rows.focus
  rw [←List.flatMap_append,focus_slots]
  have rot := rule_order p hp r ord (componentIndex i.val) (fun _ => rfl)
  rw [components p.terms.flatten] at rot
  have all : p.terms.flatten.filterMap Sum.getRight?=vars p.terms := by
    unfold vars; congr 1; funext s; cases s <;> rfl
  rwa [all,(wn p hp).2.1 i.val i.isLt] at rot

def val (terminal:T→G) (w:List (T⊕ℕ)) (r:Tuple T) :=
  ((w.flatMap (block (fun t => [t]) r)).map terminal).prod

def cellLiteral (terminal:T→G) : Symbol T→G
  | .inl t => terminal t
  | .inr _ => 1

def cellVar (terminal:T→G) : Symbol T→Tuple T→G
  | .inl _,_ => 1
  | .inr (_,j),r => ((r.getD j []).map terminal).prod

theorem rule_value (terminal:T→G) (p:Rule T N) (w:List (T⊕ℕ)) (args:List (Tuple T)) :
    val terminal w (evalTerms args p.terms)=rowProduct
      (evaluateCell WellNestedWordProblem.SiblingGap.child (cellLiteral terminal) (cellVar terminal) (fun k => args.getD k [])) (expand p w) := by
  have flat : (expand p w).flatMap (evalSymbol args)=w.flatMap (block (fun t => [t]) (evalTerms args p.terms)) := by
    simpa [scope,render,expand] using scope_eval ([w]:Tuple (T⊕ℕ)) p args
  unfold val rowProduct
  rw [←flat,List.map_flatMap,List.flatMap_def,List.prod_flatten,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro s _
  cases s with
  | inl t => simp [evaluateCell,WellNestedWordProblem.SiblingGap.child,cellLiteral,evalSymbol]
  | inr x => rcases x with ⟨i,j⟩; rfl

theorem focus_value (terminal:T→G) (p:Rule T N) (w:List (T⊕ℕ)) (args:List (Tuple T))
    (i:Fin args.length) (r:Tuple T) : val terminal ((expand p w).flatMap (emit i.val args)) r=
      val terminal w (evalTerms (args.set i.val r) p.terms) := by
  have e := render_compose ([w]:Tuple (T⊕ℕ)) (layer p i.val args) r
  rw [layer_plug _ _ _ i.isLt] at e
  have words : (expand p w).flatMap (emit i.val args)=(compose [w] (layer p i.val args)).flatten := by
    unfold compose layer WNPlane.Contexts.mapWords expand
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.map_cons,List.map_nil,List.flatMap_assoc]
    apply List.flatMap_congr
    intro s _
    cases s with
    | inl t => rfl
    | inr j => exact (WNPlane.getD_map (List.flatMap (emit i.val args)) p.terms j []).symm
  have eq : ((expand p w).flatMap (emit i.val args)).flatMap (block (fun t => [t]) r)=w.flatMap (block (fun t => [t]) (evalTerms (args.set i.val r) p.terms)) := by
    rw [words]; simpa only [render,List.flatten_cons,List.flatten_nil,List.append_nil] using e
  exact congrArg (fun y:List T => (y.map terminal).prod) eq

#print axioms focus_order
#print axioms rule_value
#print axioms focus_value
end WellNestedWordProblem.OrderedBranch.TwoRows
