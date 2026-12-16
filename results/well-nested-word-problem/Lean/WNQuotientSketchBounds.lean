import WNQuotientSketch

/-! Finite labels and contraction for a routing tree. A unary chain
only regroups existing components, so contraction never increases
the number of variable slots in the surviving bounded label. -/
namespace WellNestedWordProblem.Quotient.SketchBounds
open WellNestedMCFG WellNestedWordProblem.Quotient.Routing WellNestedWordProblem.Quotient.Sketch WellNestedWordProblem.Quotient.SlotTemplate
variable {T N X : Type} {G : Grammar T N}

structure Bound (k B : Nat) (s : Shape) : Prop where
  out : s.length≤k
  size : s.flatten.length≤B*k
  coords : ∀v∈s.flatten,v.1<B ∧ v.2<k

inductive Checked (k B : Nat) : Plan→Prop
  | blank (n : Nat) (bound : n≤k) : Checked k B (.blank n)
  | tip (s : Shape) (bound : Bound k B s) : Checked k B (.tip s)
  | fork (s : Shape) (cs : List Plan) (bound : Bound k B s) (count : cs.length≤B)
      (branch : 2≤(cs.filter live).length) (lower : ∀c∈cs,Checked k B c) : Checked k B (.fork s cs)

theorem rootBound {p : Plan} (w : Checked k B p) : Bound k B (layout p) := by
  cases w with
  | blank n b => exact ⟨by simp [layout,b],by simp [layout],by simp [layout]⟩
  | tip _ b => exact b
  | fork _ _ b _ _ _ => exact b

theorem valid_retag {p : Plan} (w : Checked k B p) (s : Shape) (b : Bound k B s) : Checked k B (retag s p) := by
  cases w with
  | blank n hn => exact .blank _ hn
  | tip _ _ => exact .tip _ b
  | fork _ cs _ count branch lower => exact .fork _ cs b count branch lower

theorem rule_perm (arity : N→Nat) (p : Rule T N) (args : List (Tuple X))
    (linear : (vars p.terms).Perm (bodyVariables arity p.body)) (widths : List.Forall₂ (fun A (ts:Tuple X) => ts.length=arity A) p.body args) :
    (run args (shape p.terms)).flatten.Perm args.flatten.flatten := by
  rw [run,MCFG.Regroup.flatten_map_flatMap,WellNestedWordProblem.Quotient.PeriodicTypes.shape_flat]
  exact (linear.flatMap (fun v _ => List.Perm.refl (fetch args v))).trans (List.Perm.of_eq (MCFG.eval_bodyVariables arity widths))

theorem ruleBound (p : Rule T N) (hp : p∈G.rules) (wn : G.WellNested)
    (rank : ∀A,G.arity A≤k) (occ : p.body.length≤B) : Bound k B (shape p.terms) := by
  have sizes (xs : List N) (o : Nat) : (WellNestedWordProblem.Quotient.LinearPorts.numbered G.arity o xs).length≤xs.length*k := by
    induction xs generalizing o with
    | nil => simp [WellNestedWordProblem.Quotient.LinearPorts.numbered]
    | cons a xs ih =>
      change ((List.range (G.arity a)).map (fun j => (o,j))++WellNestedWordProblem.Quotient.LinearPorts.numbered G.arity (o+1) xs).length≤_
      simp only [List.length_append,List.length_map,List.length_range,List.length_cons,Nat.succ_mul]
      have := rank a; have := ih (o+1); omega
  have lin := (wn p hp).1
  constructor
  · simpa using (G.valid p hp).1.trans_le (rank p.head)
  · rw [WellNestedWordProblem.Quotient.PeriodicTypes.shape_flat,lin.length_eq]
    exact (sizes p.body 0).trans (Nat.mul_le_mul_right _ occ)
  · rw [WellNestedWordProblem.Quotient.PeriodicTypes.shape_flat]
    intro v mem
    have b := lin.mem_iff.mp mem
    obtain ⟨pair,hp,hm⟩ := List.mem_flatMap.mp b
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact ⟨(List.mem_zipIdx' hp).1.trans_le occ,(List.mem_range.mp hj).trans_le (rank pair.1)⟩

theorem dead_flat (ps : List Plan) (off : ∀q∈ps,live q=false) : (ps.map layout).flatten.flatten=[] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := off p (by simp)
    have tail := ih (fun q h => off q (by simp [h]))
    cases p with
    | blank n => simp [layout,tail]
    | tip | fork => simp [live] at h

theorem one_bound (p : Rule T N) (hp : p∈G.rules) (wn : G.WellNested) (rank : ∀A,G.arity A≤k)
    (left right : List Plan) (q : Plan) (good : Checked k B q) (offL : ∀z∈left,live z=false) (offR : ∀z∈right,live z=false)
    (dims : List.Forall₂ (fun A (s:Shape) => s.length=G.arity A) p.body ((left++q::right).map layout)) :
    Bound k B (run ((left++q::right).map layout) (shape p.terms)) := by
  have perm := rule_perm G.arity p _ (wn p hp).1 dims
  simp only [List.map_append,List.map_cons,List.flatten_append,List.flatten_cons,dead_flat _ offL,
    dead_flat _ offR,List.nil_append,List.append_nil] at perm
  let b := rootBound good
  simp only [List.map_append,List.map_cons]
  exact ⟨by simpa using (G.valid p hp).1.trans_le (rank p.head),perm.length_eq.trans_le b.size,
    fun v hv => b.coords v (perm.mem_iff.mp hv)⟩

theorem alternatives (ps : List Plan) :
    (∀z∈ps,live z=false) ∨
    (∃left q right,ps=left++q::right ∧ live q ∧ (∀z∈left,live z=false) ∧ (∀z∈right,live z=false)) ∨
    2≤(ps.filter live).length := by
  by_cases off : ∀z∈ps,live z=false
  · exact .inl off
  · push Not at off
    obtain ⟨q,member,on⟩ := off
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp member
    have pos : live q=true := by simpa using on
    by_cases lo : ∀z∈l,live z=false
    · by_cases ro : ∀z∈r,live z=false
      · exact .inr (.inl ⟨l,q,r,rfl,pos,lo,ro⟩)
      · push Not at ro; obtain ⟨x,hx,yes⟩ := ro
        have any : x∈r.filter live := by simp [hx,show live x=true by simpa using yes]
        have long_ := List.length_pos_of_mem any
        exact .inr (.inr (by simp [List.filter_append,pos]; omega))
    · push Not at lo; obtain ⟨x,hx,yes⟩ := lo
      have any : x∈l.filter live := by simp [hx,show live x=true by simpa using yes]
      have long_ := List.length_pos_of_mem any
      exact .inr (.inr (by simp [List.filter_append,pos]; omega))

#print axioms one_bound
end WellNestedWordProblem.Quotient.SketchBounds
