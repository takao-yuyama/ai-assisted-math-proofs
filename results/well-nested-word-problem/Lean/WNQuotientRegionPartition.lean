import WNQuotientRegionTree
import WNQuotientLinearPorts

/-! Cutting a genuine KS derivation at the first accumulation of M marks.
The resulting ordered tree retains all actual plugs, the mass of every
closed region and the exact additive decomposition of the whole word. -/
namespace WellNestedWordProblem.Quotient.RegionPartition
open WellNestedMCFG WellNestedWordProblem.Quotient.GrammarFragments WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionWeights
  WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.VariableBudget
variable {N T : Type} {G : Grammar T N}

def closedWeight (f : T→Nat) (c : Cut G) := MCFG.value (weight f) (forest c.children)
structure State (f : T→Nat) (M U : Nat) (c : Cut G) : Prop where
  small : weight f c.top<M
  below : ∀r∈forest c.children,M≤weight f r ∧ weight f r≤U
  conservation : ∀g : T→Nat,weight g c.top+closedWeight g c=MCFG.value g (output c.top).flatten
  portLinearity : ∀r∈c.top::forest c.children,WellNestedWordProblem.Quotient.LinearPorts.Linear r

private theorem bind {X Y : Type} (f : Y→Nat) (g : X→List Y) (l : List X) :
    MCFG.value f (l.flatMap g)=MCFG.value (fun x => MCFG.value f (g x)) l := by
  induction l with | nil => rfl | cons x xs ih => simp only [List.flatMap_cons,MCFG.value_append,MCFG.value_cons,ih]

private theorem split_sum {X : Type} (u v : X→Nat) (xs : List X) :
    MCFG.value u xs+MCFG.value v xs=MCFG.value (fun x => u x+v x) xs := by
  induction xs with | nil => simp | cons x xs ih => simp only [MCFG.value_cons]; omega

private theorem bound_sum {X : Type} (f : X→Nat) (xs : List X) (m : Nat) (h : ∀x∈xs,f x<m) :
    MCFG.value f xs≤xs.length*(m-1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    simp only [MCFG.value_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem value_congr {X : Type} {u v : X→Nat} {xs : List X} (h : ∀x∈xs,u x=v x) :
    MCFG.value u xs=MCFG.value v xs := congrArg List.sum (List.map_congr_left h)

structure Invariant (G : Grammar T N) where
  property : Piece G→Prop
  combine : ∀p : Rule T N,∀hp : p∈G.rules,∀cs : List (Piece G),∀h : cs.map Piece.root=p.body,
    (∀q∈cs,property q) → property (WellNestedWordProblem.Quotient.RegionInterfaces.combine p hp cs h)
  boundary : ∀A ws (d : G.Derives A ws),property (WellNestedWordProblem.Quotient.RegionInterfaces.boundary A ws d)

def Invariant.holds (I : Invariant G) (c : Cut G) := ∀r∈c.top::forest c.children,I.property r

private def trivialInvariant (G : Grammar T N) : Invariant G :=
  ⟨fun _ => True,fun _ _ _ _ _ => trivial,fun _ _ _ => trivial⟩

theorem step_with (I : Invariant G) (f : T→Nat) {M B a : Nat} (positive : 0<M) (wn : G.WellNested)
    (p : Rule T N) (hp : p∈G.rules) (arity : p.body.length≤B) (letters : MCFG.value f (terminals p.terms)≤a)
    (cs : List (Cut G)) (heads : cs.map (fun c => c.top.root)=p.body)
    (all : ∀c∈cs,State f M (B*(M-1)+a) c ∧ I.holds c) :
    ∃c : Cut G,c.top.root=p.head ∧ output c.top=evalTerms (cs.map (fun k => output k.top)) p.terms ∧
      State f M (B*(M-1)+a) c ∧ I.holds c := by
  have valid (c) (h : c∈cs) := (all c h).1
  let c := assemble p hp cs heads
  have own (g : T→Nat) : weight g c.top=MCFG.value g (terminals p.terms)+MCFG.value (fun k : Cut G => weight g k.top) cs := by
    simpa only [c,assemble,MCFG.value,List.map_map,Function.comp_def] using
      owned g p hp (cs.map Cut.top) (by simpa [List.map_map,Function.comp_def] using heads) wn
  have rest (g : T→Nat) : closedWeight g c=MCFG.value (closedWeight g) cs := by
    rw [closedWeight,show c=assemble p hp cs heads from rfl,below_assemble,bind]; rfl
  have result : output c.top=evalTerms (cs.map (fun k => output k.top)) p.terms := by
    simpa only [c,assemble,List.map_map,Function.comp_def] using output_combine p hp
      (cs.map Cut.top) (by simpa [List.map_map,Function.comp_def] using heads)
  have typed : List.Forall₂ (fun A (ws : Tuple T) => ws.length=G.arity A) p.body (cs.map (fun k => output k.top)) := by
    rw [←heads]; clear own rest result heads c valid all
    induction cs with | nil => exact .nil | cons k ks ih => exact .cons (derives k.top).arity ih
  have conservation (g : T→Nat) : weight g c.top+closedWeight g c=MCFG.value g (output c.top).flatten := by
    rw [result,MCFG.terminal_contribution_formula g G.arity p _ (wn p hp).1 typed,own,rest,Nat.add_assoc,split_sum,
      MCFG.value_flatten_twice]
    congr 1
    simpa only [MCFG.value,List.map_map,Function.comp_def] using (value_congr (xs:=cs) (u:=fun c => weight g c.top+closedWeight g c)
      (v:=fun c => MCFG.value g (output c.top).flatten) (fun k h => (valid k h).conservation g))
  have upper : weight f c.top≤B*(M-1)+a := by
    have size : cs.length≤B := (by simpa using congrArg List.length heads : cs.length=p.body.length) ▸ arity
    have child := (bound_sum (fun k : Cut G => weight f k.top) cs M (fun k h => (valid k h).small)).trans (Nat.mul_le_mul_right _ size)
    rw [own]; omega
  have below : ∀r∈forest c.children,M≤weight f r ∧ weight f r≤B*(M-1)+a := by
    rw [show c=assemble p hp cs heads from rfl,below_assemble]
    intro r hr
    obtain ⟨k,mem,inside⟩ := List.mem_flatMap.mp hr
    exact (valid k mem).below r inside
  have portcount : ∀r∈c.top::forest c.children,WellNestedWordProblem.Quotient.LinearPorts.Linear r := by
    intro r member
    rcases List.mem_cons.mp member with rfl|lower
    · apply WellNestedWordProblem.Quotient.LinearPorts.combined p hp (cs.map Cut.top) (by simpa [List.map_map,Function.comp_def] using heads) wn
      intro t ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact (valid q hq).portLinearity _ (by simp)
    · rw [show c=assemble p hp cs heads from rfl,below_assemble] at lower
      obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp lower
      exact (valid q hq).portLinearity _ (by simp [hr])
  have preserved : I.holds c := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|lower
    · apply I.combine p hp _ (by simpa [List.map_map,Function.comp_def] using heads)
      intro q hq; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
      exact (all a ha).2 _ (by simp)
    · rw [show c=assemble p hp cs heads from rfl,below_assemble] at lower
      obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp lower
      exact (all a ha).2 _ (by simp [hr])
  by_cases close : M≤weight f c.top
  · refine ⟨reset c,rfl,?_,⟨?_,?_,?_,?_⟩,?_⟩
    · simpa [reset] using result
    · simpa [reset] using positive
    · rw [below_reset]; intro r mem
      rcases List.mem_cons.mp mem with rfl|lower
      · exact ⟨close,upper⟩
      · exact below r lower
    · intro g
      change weight g (boundary _ _ (derives c.top))+MCFG.value (weight g) (forest (reset c).children)=MCFG.value g (output (boundary _ _ (derives c.top))).flatten
      rw [boundary_weight,Nat.zero_add,below_reset,MCFG.value_cons,output_boundary]
      exact conservation g
    · rw [below_reset]
      intro r member
      rcases List.mem_cons.mp member with rfl|lower
      · exact WellNestedWordProblem.Quotient.LinearPorts.stopped _ _ (derives c.top)
      · exact portcount r lower
    · intro r hr; rw [below_reset] at hr
      rcases List.mem_cons.mp hr with rfl|lower
      · exact I.boundary _ _ (derives c.top)
      · exact preserved _ lower
  · exact ⟨c,rfl,result,⟨by omega,below,conservation,portcount⟩,preserved⟩

theorem step (f : T→Nat) {M B a : Nat} (positive : 0<M) (wn : G.WellNested)
    (p : Rule T N) (hp : p∈G.rules) (arity : p.body.length≤B) (letters : MCFG.value f (terminals p.terms)≤a)
    (cs : List (Cut G)) (heads : cs.map (fun c => c.top.root)=p.body)
    (valid : ∀c∈cs,State f M (B*(M-1)+a) c) :
    ∃c : Cut G,c.top.root=p.head ∧ output c.top=evalTerms (cs.map (fun k => output k.top)) p.terms ∧
      State f M (B*(M-1)+a) c := by
  obtain ⟨c,root,word,state,_⟩ := step_with (trivialInvariant G) f positive wn p hp arity letters cs heads
    (fun c hc => ⟨valid c hc,by intro _ _; trivial⟩)
  exact ⟨c,root,word,state⟩

theorem partition_with (I : Invariant G) (f : T→Nat) {M B a : Nat} (positive : 0<M) (wn : G.WellNested)
    (bounds : ∀p∈G.rules,p.body.length≤B ∧ MCFG.value f (terminals p.terms)≤a)
    {A : N} {ws : Tuple T} (d : G.Derives A ws) :
    ∃c : Cut G,c.top.root=A ∧ output c.top=ws ∧ State f M (B*(M-1)+a) c ∧ I.holds c := by
  refine Grammar.Derives.rec
    (motive_1:=fun A ws _ => ∃c : Cut G,c.top.root=A ∧ output c.top=ws ∧ State f M (B*(M-1)+a) c ∧ I.holds c)
    (motive_2:=fun names tuples _ => ∃cs : List (Cut G),cs.map (fun c => c.top.root)=names ∧
      cs.map (fun c => output c.top)=tuples ∧ ∀c∈cs,State f M (B*(M-1)+a) c ∧ I.holds c) ?_ ?_ ?_ d
  · intro p member args _ ih; obtain ⟨cs,names,rfl,ok⟩ := ih
    exact step_with I f positive wn p member (bounds p member).1 (bounds p member).2 cs names ok
  · exact ⟨[],rfl,rfl,by simp⟩
  · intro A w ns ws _ _ ih ihs
    obtain ⟨c,rfl,rfl,ok⟩ := ih
    obtain ⟨cs,rfl,rfl,oks⟩ := ihs
    exact ⟨c::cs,rfl,rfl,by simpa using And.intro ok oks⟩

theorem partition (f : T→Nat) {M B a : Nat} (positive : 0<M) (wn : G.WellNested)
    (bounds : ∀p∈G.rules,p.body.length≤B ∧ MCFG.value f (terminals p.terms)≤a)
    {A : N} {ws : Tuple T} (d : G.Derives A ws) :
    ∃c : Cut G,c.top.root=A ∧ output c.top=ws ∧ State f M (B*(M-1)+a) c := by
  obtain ⟨c,n,w,v,_⟩ := partition_with (trivialInvariant G) f positive wn bounds d
  exact ⟨c,n,w,v⟩

#print axioms partition
end WellNestedWordProblem.Quotient.RegionPartition
