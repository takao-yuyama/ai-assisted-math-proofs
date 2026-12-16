import SurfaceMCFGRecoding

/-! Finite-state intersection followed by a letterwise erasing output map,
with a finite production table and the original component bound. -/

namespace WellNestedWordProblem.SurfaceMCFG.Recoding
open WellNestedWordProblem.ThreeTree.Grammar (RuleBound)
open WellNestedWordProblem.WellNestedInsertion (Rule Raw RawLanguage Slot Tuple single)

def run (step : Q→M→Q) (q : Q) (w : List M) := w.foldl step q
abbrev Profile (k : Nat) (Q : Type) := Fin k→Q→Q
abbrev Name (N T Q : Type) (k : Nat) := Option (Slot N T×Profile k Q)

def profile (step : Q→M→Q) (xs : Tuple M) : Profile k Q := fun i q => run step q (xs i.val)

def extend (h : Profile k Q) (i : Nat) (q : Q) := if yes : i<k then h ⟨i,yes⟩ q else q

def compose (p : Rule N T) (args : Fin p.n→Profile k Q) : Profile k Q :=
  fun i q => (p.refs i).foldl (fun v r => extend (args r.1) r.2 v) q

theorem profile_rows (step : Q→M→Q) (p : Rule N T) (cap : RuleBound k p) (xs : Fin p.n→Tuple M) :
    profile (k := k) step (rows p xs)=compose p (fun i => profile step (xs i)) := by
  funext i q
  have fold (l : List (Fin p.n×Nat)) (v : Q) (bound : ∀r∈l,r.2<k) :
      run step v (l.flatMap (fun r => xs r.1 r.2))=l.foldl (fun a r => extend (profile step (xs r.1) : Profile k Q) r.2 a) v := by
    induction l generalizing v with
    | nil => rfl
    | cons a l ih =>
      have ha := bound a (by simp)
      simp only [List.flatMap_cons,run,List.foldl_append,List.foldl_cons,extend,ha,dite_eq_left,profile]
      exact ih _ (fun r hr => bound r (by simp [hr]))
  exact fold _ _ (cap i)

noncomputable def allFunctions (dom : List A) (cod : List B) (base : B) : List (A→B) := open Classical in
  match dom with
  | [] => [fun _ => base]
  | d::ds => cod.flatMap (fun b => (allFunctions ds cod base).map (fun old i => if i=d then b else old i))

theorem functions_full (dom : List A) (cod : List B) (base : B) (covers : ∀x,x∈dom) (hit : ∀y,y∈cod)
    (f : A→B) : f∈allFunctions dom cod base := by
  classical
  have restricted (l : List A) : ∃h∈allFunctions l cod base,∀x∈l,h x=f x := by
    induction l with
    | nil => exact ⟨fun _ => base,by simp [allFunctions],by simp⟩
    | cons x xs ih =>
      obtain ⟨h,mem,old⟩ := ih
      let u := fun i => if i=x then f x else h i
      refine ⟨u,List.mem_flatMap.mpr ⟨f x,hit _,List.mem_map.mpr ⟨h,mem,rfl⟩⟩,?_⟩
      intro y hy
      by_cases e : y=x
      · simp [u,e]
      · simp [u,e,old y ((List.mem_cons.mp hy).resolve_left e)]
  obtain ⟨h,hm,eq⟩ := restricted dom
  rwa [show h=f from funext (fun i => eq i (covers i))] at hm

def unary (a : A) (c : Slot A U) : Rule A U := ⟨a,1,fun _ => c,[[(0,0)]]⟩
def emptyRule (a : A) : Rule A U := ⟨a,0,Fin.elim0,[]⟩

theorem unary_result (a : A) (c : Slot A U) (xs : Fin 1→Tuple U) : (unary a c).eval xs=single (xs 0 0) := by
  funext i; cases i with | zero => simp [unary,Rule.eval,Rule.refs,single] | succ i => rfl

theorem empty_result (a : A) (xs : Fin 0→Tuple U) : (emptyRule a).eval xs=single [] := by
  funext i; cases i <;> rfl

private theorem unary_wf (a : A) (c : Slot A U) (pos : 0<k) : (unary a c).Linear ∧ RuleBound k (unary a c) := by
  have mem (i : Nat) (v : Fin 1×Nat) (use : v∈(unary a c).refs i) : i=0 ∧ v.2=0 := by
    cases i with
    | zero => have e := List.mem_singleton.mp use; simp [e]
    | succ i => cases use
  refine ⟨⟨fun i => ?_,fun i j ne v u w => ne ((mem _ _ u).1.trans (mem _ _ w).1.symm)⟩,?_⟩
  · cases i with
    | zero => change ([(0,0)] : List (Fin 1×Nat)).Nodup; simp
    | succ i => exact .nil
  · intro i v hv; rw [(mem _ _ hv).2]; exact pos

private theorem empty_wf (a : A) : (emptyRule (U := U) a).Linear ∧ RuleBound k (emptyRule (U := U) a) := by
  exact ⟨⟨fun _ => .nil,fun _ _ _ ⟨s,_⟩ => s.elim0⟩,fun _ ⟨s,_⟩ => s.elim0⟩

def tagRule (p : Rule N T) (pf : Fin p.n→Profile k Q) : Rule (Name N T Q k) U :=
  ⟨some (.name p.head,compose p pf),p.n,fun i => .name (some (p.child i,pf i)),p.output⟩

def tokenRule (step : Q→M→Q) (f : M→T) (out : M→Option U) (m : M) : Rule (Name N T Q k) U :=
  let name : Name N T Q k := some (.literal (f m),profile step (single [m]))
  match out m with | none => emptyRule name | some x => unary name (.literal x)

def rootRule (root : N) (pf : Profile k Q) : Rule (Name N T Q k) U := unary none (.name (some (.name root,pf)))

noncomputable def profiles (qs : List Q) (q0 : Q) (k : Nat) : List (Profile k Q) :=
  allFunctions (List.finRange k) (allFunctions qs qs q0) id

theorem profiles_full (qs : List Q) (q0 : Q) (full : ∀q,q∈qs) (pf : Profile k Q) : pf∈profiles qs q0 k :=
  functions_full _ _ _ List.mem_finRange (functions_full qs qs q0 full full) pf

noncomputable def table (rs : List (Rule N T)) (root : N) (step : Q→M→Q) (f : M→T) (out : M→Option U)
    (ms : List M) (qs : List Q) (q0 : Q) (pos : 0<k) (accept : Q→Prop) : List (Rule (Name N T Q k) U) := open Classical in
  ((profiles qs q0 k).filter (fun pf => decide (accept (pf ⟨0,pos⟩ q0)))).map (rootRule root) ++
  ms.map (tokenRule step f out) ++ rs.flatMap (fun p => (allFunctions (List.finRange p.n)
    (profiles qs q0 k) (fun _ => id)).map (fun pf => tagRule p pf))

theorem table_wf {rs : List (Rule N T)} {root : N} {step : Q→M→Q} {f : M→T} {out : M→Option U}
    {ms : List M} {qs : List Q} {q0 : Q} {k : Nat} {pos : 0<k} {accept : Q→Prop}
    (orig : ∀p∈rs,p.Linear ∧ RuleBound k p)
    (p : Rule (Name N T Q k) U) (hp : p∈table rs root step f out ms qs q0 pos accept) :
    p.Linear ∧ RuleBound k p := by
  rcases List.mem_append.mp hp with non | tail
  · rcases List.mem_append.mp non with root_ | leaf
    · obtain ⟨pf,_,rfl⟩ := List.mem_map.mp root_; exact unary_wf _ _ pos 
    · obtain ⟨m,_,rfl⟩ := List.mem_map.mp leaf
      unfold tokenRule; split
      · exact empty_wf ..
      · exact unary_wf _ _ pos
  · obtain ⟨r,mem,l⟩ := List.mem_flatMap.mp tail
    obtain ⟨pf,_,rfl⟩ := List.mem_map.mp l
    exact orig r mem

end WellNestedWordProblem.SurfaceMCFG.Recoding
