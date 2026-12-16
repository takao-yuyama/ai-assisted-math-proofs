import WNPlaneSyllableLayout
import WNPlaneLift
import KanazawaSalvati.Contribution

/-! Trace layouts for an actual linear nondeleting Kanazawa–Salvati rule.
Every child component occurs exactly once among the symbols of its rows. -/
namespace WNPlane.SyllableRule
open WellNestedMCFG SyllableTrace
variable {T A N : Type}

def word (edge : T→Trace) (w : List T) := summarize (w.map edge)
def tuple (edge : T→Trace) (ws : Tuple T) := ws.map (word edge)
def lookup (args : List (List Trace)) (v : Variable) := (args.getD v.1 []).getD v.2 .empty
def sym (edge : T→Trace) (args : List (List Trace)) : Symbol T→Trace := Sum.elim edge (lookup args)
def rows (edge : T→Trace) (args : List (List Trace)) (ts : List (Term T)) :=
  ts.map (List.map (sym edge args))

private theorem get_value (edge : T→Trace) (args : List (Tuple T)) (v : Variable) :
    word edge ((args.getD v.1 []).getD v.2 [])=lookup (args.map (tuple edge)) v := by
  obtain ⟨i,j⟩ := v
  unfold lookup
  change _=((args.map (tuple edge)).getD i []).getD j _
  cases h : args[i]? with
  | none =>
    simp [List.getD_eq_getElem?_getD,h,word]
  | some u =>
    cases k : u[j]? <;> simp [List.getD_eq_getElem?_getD,h,k,tuple,word]

theorem evaluation (edge : T→Trace) (args : List (Tuple T)) (ts : List (Term T)) :
    tuple edge (evalTerms args ts)=(rows edge (args.map (tuple edge)) ts).map summarize := by
  simp only [tuple,evalTerms,rows,List.map_map]
  apply List.map_congr_left
  intro r hr
  clear hr
  change word edge (r.flatMap (evalSymbol args))=summarize (r.map (sym edge (args.map (tuple edge))))
  induction r with
  | nil => rfl
  | cons s r ih =>
    have v : word edge (evalSymbol args s)=sym edge (args.map (tuple edge)) s := by
      cases s with
      | inl t => simp [word,sym,evalSymbol]
      | inr q => exact get_value edge args q
    change word edge (evalSymbol args s++r.flatMap (evalSymbol args))=_
    unfold word at ih v ⊢
    rw [List.map_append,sum_append,v,ih]
    rfl

private theorem numbered (arg : List (List Trace)) :
    (WellNestedWordProblem.MCFG.numberedComponents (arg.map List.length)).map (lookup arg)=arg.flatten := by
  simp only [WellNestedWordProblem.MCFG.numberedComponents,List.zipIdx_map,List.flatMap_map,List.map_flatMap,List.map_map]
  change arg.zipIdx.flatMap (fun p => (List.range p.1.length).map (fun j => (arg.getD p.2 []).getD j .empty))=_
  have step (p : List Trace×ℕ) (hp : p∈arg.zipIdx) :
      (List.range p.1.length).map (fun j => (arg.getD p.2 []).getD j .empty)=p.1 := by
    have e := List.mem_zipIdx' hp
    have read : arg.getD p.2 []=p.1 := by rw [←List.getElem_eq_getD (h:=e.1)]; exact e.2.symm
    rw [read]; exact WellNestedWordProblem.MCFG.map_getD_range _ _
  rw [List.flatMap_congr step,List.flatMap_def,List.zipIdx_map_fst]

private theorem partition (ls : List (Symbol T)) (f : T→Trace) (g : Variable→Trace) :
    (ls.map (Sum.elim f g)).Perm
      ((ls.filterMap (fun s => match s with | .inl t => some t | .inr _ => none)).map f ++
       (ls.filterMap (fun s => match s with | .inl _ => none | .inr v => some v)).map g) := by
  induction ls with
  | nil => exact .nil
  | cons s ls ih =>
    cases s with
    | inl _ => exact ih.cons _
    | inr v =>
      apply List.perm_iff_count.mpr
      intro z
      have e := List.perm_iff_count.mp ih z
      simp only [List.map_cons,List.filterMap_cons,List.map_cons,List.count_append,List.count_cons,Sum.elim_inr] at e ⊢
      split <;> omega

private theorem flat_rows (edge : T→Trace) (args : List (List Trace)) (ts : List (Term T)) :
    (rows edge args ts).flatten=ts.flatten.map (sym edge args) := by
  induction ts with
  | nil => rfl
  | cons a l ih =>
    change a.map _ ++ (rows edge args l).flatten=(a++l.flatten).map _
    rw [List.map_append,ih]

theorem symbol_perm {edge : T→Trace} {arity : N→ℕ} (p : Rule T N) (args : List (List Trace))
    (linear : (vars p.terms).Perm (bodyVariables arity p.body)) (sizes : args.map List.length=p.body.map arity) :
    (rows edge args p.terms).flatten.Perm ((terminals p.terms).map edge++args.flatten) := by
  have varsEq := linear.map (lookup args)
  rw [WellNestedWordProblem.MCFG.bodyVariables_numbered,←sizes,numbered] at varsEq
  have all := partition p.terms.flatten edge (lookup args)
  rw [flat_rows]
  exact all.trans (List.Perm.append_left _ varsEq)

theorem readable_subterms {edge : T→Trace} {arity : N→ℕ} (p : Rule T N) (args : List (List Trace))
    (linear : (vars p.terms).Perm (bodyVariables arity p.body)) (sizes : args.map List.length=p.body.map arity)
    (content : ∀row∈rows edge args p.terms,summarize row≠.bad) :
    ∀a∈(terminals p.terms).map edge++args.flatten,a≠.bad := by
  intro a ha
  have mem := (symbol_perm p args linear sizes (edge:=edge)).mem_iff.mpr ha
  obtain ⟨r,hr,member⟩ := List.mem_flatten.mp mem
  rintro rfl
  obtain ⟨pre,post,eq⟩ := List.append_of_mem member
  exact content _ hr (by simp [eq,sum_append])

#print axioms symbol_perm
end WNPlane.SyllableRule
