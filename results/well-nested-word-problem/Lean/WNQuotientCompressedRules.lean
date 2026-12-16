import WNQuotientSketchBounds

/-! A finite-label routing tree represents the full symbolic layout of a
genuine region. Arbitrary chains with a single positive child are folded
into that child's top label. Nodes with no surviving variables need only
their output rank. -/
namespace WellNestedWordProblem.Quotient.CompressedRules
open WellNestedMCFG WellNestedWordProblem.Quotient.Routing WellNestedWordProblem.Quotient.Sketch WellNestedWordProblem.Quotient.SketchBounds WellNestedWordProblem.Quotient.SlotTemplate
  WellNestedWordProblem.Quotient.RegionInterfaces
variable {T N : Type} {G : Grammar T N}

structure Rep (k B : Nat) (p : Piece G) (z : Plan) : Prop where
  valid : Checked k B z
  holes : span z=p.ports.length
  width : (layout z).length=G.arity p.root
  output : ∀args : List (Tuple Variable),evaluate args z=run args (shape p.terms)

def Packed (k B : Nat) (p : Piece G) := ∃z,Rep k B p z

theorem body (ps : List (Piece G)) (ok : ∀p∈ps,Packed k B p) :
    ∃zs : List Plan,List.Forall₂ (Rep k B) ps zs := by
  induction ps with
  | nil => exact ⟨[],.nil⟩
  | cons p ps ih =>
    obtain ⟨z,rep⟩ := ok p (by simp)
    obtain ⟨zs,rps⟩ := ih (fun q h=>ok q (by simp [h]))
    exact ⟨z::zs,.cons rep rps⟩

theorem forest_span {ps : List (Piece G)} {zs : List Plan} (rep : List.Forall₂ (Rep k B) ps zs) :
    spans zs=(ps.flatMap Piece.ports).length := by
  induction rep with | nil => rfl | cons h _ ih => simp [spans,h.holes,ih]

theorem forest_widths {ps : List (Piece G)} {zs : List Plan} (rep : List.Forall₂ (Rep k B) ps zs) :
    List.Forall₂ (fun A (s:Shape) => s.length=G.arity A) (ps.map Piece.root) (zs.map layout) := by
  induction rep with | nil => exact .nil | cons h _ ih => exact .cons h.width ih

theorem forest_run {ps : List (Piece G)} {zs : List Plan} (rep : List.Forall₂ (Rep k B) ps zs) (args : List (Tuple Variable)) :
    evaluateKids args zs=children args ps := by
  induction rep generalizing args with | nil => rfl | cons h _ ih => simp only [evaluateKids,children,h.output,h.holes,ih]

private theorem all_checked {ps : List (Piece G)} {zs : List Plan} (rep : List.Forall₂ (Rep k B) ps zs) :
    ∀z∈zs,Checked k B z := by
  induction rep with | nil => simp | cons h _ ih => simpa using And.intro h.valid ih

private theorem all_blank (qs : List Plan) (off : ∀z∈qs,live z=false) (as : List (Tuple Variable)) :
    evaluateKids as qs=qs.map layout := by
  induction qs generalizing as with
  | nil => rfl
  | cons q qs ih =>
    have stop := off q (by simp)
    have rest := ih (fun z mem => off z (by simp [mem])) as
    cases q with
    | blank n => simpa [evaluateKids,evaluate,span,layout] using rest
    | tip | fork => simp [live] at stop

private theorem spans_append (xs ys : List Plan) : spans (xs++ys)=spans xs+spans ys := by
  induction xs with | nil => simp [spans] | cons p ps ih => simp [spans,ih,Nat.add_assoc]

theorem combined (p : Rule T N) (member : p∈G.rules) (ps : List (Piece G)) (names : ps.map Piece.root=p.body)
    (wn : G.WellNested) (rank : ∀A,G.arity A≤k) (count : p.body.length≤B) (ok : ∀r∈ps,Packed k B r) :
    Packed k B (combine p member ps names) := by
  obtain ⟨zs,reps⟩ := body ps ok
  have dims := forest_widths reps
  rw [names] at dims
  have childrenOk := all_checked reps
  have eqs (as : List (Tuple Variable)) :
      run as (shape (combine p member ps names).terms)=run (evaluateKids as zs) (shape p.terms) := by
    rw [WellNestedWordProblem.Quotient.Routing.combined,forest_run reps]
  have sz := forest_span reps
  obtain dead|⟨left,z,right,eq,on,lo,ro⟩|branch := alternatives zs
  · refine ⟨.blank (G.arity p.head),.blank _ (rank _),?_,by simp [layout,combine],?_⟩
    · exact (blank_sem (X:=Variable) zs dead [] []).2.symm.trans sz
    · intro args
      rw [eqs,all_blank zs dead]
      change List.replicate _ []=_
      symm; apply List.eq_replicate_iff.mpr
      have perm := rule_perm G.arity p _ (wn p member).1 dims
      rw [dead_flat _ dead] at perm
      exact ⟨by simpa using (G.valid p member).1,List.flatten_eq_nil_iff.mp (List.perm_nil.mp perm)⟩
  · subst zs
    let s := run ((left++z::right).map layout) (shape p.terms)
    have valid := childrenOk z (by simp)
    have label := one_bound p member wn rank left right z valid lo ro dims
    refine ⟨retag s z,valid_retag valid s label,?_,?_,?_⟩
    · rw [retag_span,spans_append,spans,(blank_sem (X:=Variable) left lo [] []).2,
          (blank_sem (X:=Variable) right ro [] []).2] at *
      simpa [combine] using sz
    · rw [retag_layout _ on]; simpa [s,combine] using (G.valid p member).1
    · intro as; rw [eqs]; exact collapse _ _ _ on lo ro as _
  · have good := ruleBound p member wn rank count
    have size := reps.length_eq
    have pslen : ps.length=p.body.length := by simpa using congrArg List.length names
    refine ⟨.fork (shape p.terms) zs,.fork _ _ good (by omega) branch childrenOk,sz,?_,?_⟩
    · simpa [layout,combine] using (G.valid p member).1
    · intro as; exact (eqs as).symm

theorem port (A : N) (ws : Tuple T) (d : G.Derives A ws) (rank : G.arity A≤k) (arity : 0<B) :
    Packed k B (boundary A ws d) := by
  let s := shape (MCFG.variableTuple (α:=T) (G.arity A) 0)
  have flat : s.flatten=(List.range (G.arity A)).map (fun j => (0,j)) := by
    rw [show s=shape (MCFG.variableTuple (α:=T) (G.arity A) 0) from rfl,WellNestedWordProblem.Quotient.PeriodicTypes.shape_flat,MCFG.vars_variableTuple]
  have width : s.length=G.arity A := by simp [s,MCFG.variableTuple]
  have bound : Bound k B s := by
    refine ⟨width.trans_le rank,?_,?_⟩
    · rw [flat,List.length_map,List.length_range]
      exact rank.trans (by simpa using Nat.mul_le_mul_right k arity)
    · rw [flat]; intro v mem
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
      exact ⟨arity,(List.mem_range.mp hj).trans_le rank⟩
  refine ⟨.tip s,.tip _ bound,rfl,width,?_⟩
  intro args
  change run [args.getD 0 []] s=run args s
  unfold run
  apply List.map_congr_left
  intro vs member
  apply List.flatMap_congr
  intro v hv
  have vv := List.mem_flatten.mpr ⟨vs,member,hv⟩
  rw [flat] at vv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp vv
  simp [fetch,List.getD]

#print axioms combined
#print axioms port
end WellNestedWordProblem.Quotient.CompressedRules
