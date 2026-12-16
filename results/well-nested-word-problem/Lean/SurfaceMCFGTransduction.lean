import SurfaceMCFGProduct

/-! Correctness of the finite-state transduction on finite linear MCFGs.
The result allows unused original letters and erased output letters. -/

namespace WellNestedWordProblem.SurfaceMCFG.Recoding
open WellNestedWordProblem.ThreeTree.Grammar (RuleBound)
open WellNestedWordProblem.WellNestedInsertion (Rule Raw RawLanguage Slot Tuple single)

structure Machine (T M U Q : Type) where
  plain : M→T
  lift : T→M
  section_ : ∀t,plain (lift t)=t
  output : M→Option U
  step : Q→M→Q
  initial : Q
  accept : Q→Prop
  states : List Q
  state_full : ∀q,q∈states
  marks : List M
  mark_full : ∀m,m∈marks

def Machine.write (d : Machine T M U Q) (w : List M) := w.flatMap (fun m => (d.output m).toList)

noncomputable def Machine.rules (d : Machine T M U Q) (rs : List (Rule N T)) (root : N) (pos : 0<k) :=
  table rs root d.step d.plain d.output d.marks d.states d.initial pos d.accept

variable (d : Machine T M U Q) {rs : List (Rule N T)} {root : N} {k : Nat} (pos : 0<k)

set_option allowUnsafeReducibility true in
attribute [local reducible] tagRule rootRule unary emptyRule

private theorem root_mem (pf : Profile k Q) (ok : d.accept (pf ⟨0,pos⟩ d.initial)) :
    rootRule root pf∈d.rules rs root pos := by
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_map.mpr
  exact ⟨pf,List.mem_filter.mpr ⟨profiles_full _ _ d.state_full _,by simpa using ok⟩,rfl⟩

private theorem token_mem (m : M) : tokenRule d.step d.plain d.output m∈d.rules rs root pos := by
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨m,d.mark_full m,rfl⟩))

private theorem tag_mem (p : Rule N T) (hp : p∈rs) (pf : Fin p.n→Profile k Q) :
    tagRule p pf∈d.rules rs root pos := by
  apply List.mem_append_right; apply List.mem_flatMap.mpr
  exact ⟨p,hp,List.mem_map.mpr ⟨pf,functions_full _ _ _ List.mem_finRange (profiles_full _ _ d.state_full) _,rfl⟩⟩

def Machine.yields (d : Machine T M U Q) (xs : Tuple M) : Tuple U := fun i => d.write (xs i)
theorem yields_single (w : List M) : d.yields (single w)=single (d.write w) := by
  funext i; cases i <;> rfl

theorem yield_rows (p : Rule N T) (xs : Fin p.n→Tuple M) (pf : Fin p.n→Profile k Q) :
    d.yields (rows p xs)=(tagRule p pf).eval (fun i => d.yields (xs i)) := by
  funext i; simp [Machine.yields,Machine.write,rows,Rule.eval,tagRule,Rule.refs,List.flatMap_assoc]

theorem generate_marked (cap : ∀p∈rs,RuleBound k p) {s : Slot N T} {xs : Tuple M} (h : Marked rs d.plain s xs) :
    Raw (d.rules rs root pos) (.name (some (s,profile d.step xs))) (d.yields xs) := by
  induction h with
  | literal m =>
    let rule := tokenRule (N := N) (k := k) d.step d.plain d.output m
    have mem : rule∈d.rules rs root pos := token_mem d pos m
    rw [yields_single]
    cases e : d.output m with
    | none =>
      rw [show rule=emptyRule (some (.literal (d.plain m),profile d.step (single [m]))) from by simp [rule,tokenRule,e]] at mem
      have produced := Raw.prod _ mem (fun i => i.elim0) (fun i => i.elim0)
      rw [empty_result _ (fun i => i.elim0)] at produced
      simpa [Machine.write,e] using produced
    | some u =>
      rw [show rule=unary (some (.literal (d.plain m),profile d.step (single [m]))) (.literal u) from by simp [rule,tokenRule,e]] at mem
      have produced := Raw.prod _ mem (fun _ => single [u]) (fun _ => Raw.literal u)
      rw [unary_result _ (.literal u) (fun _ => single [u])] at produced
      simpa [Machine.write,e,single] using produced
  | prod p hp xs _ ih =>
    let pf : Fin p.n→Profile k Q := fun i => profile d.step (xs i)
    rw [profile_rows d.step p (cap p hp),yield_rows d p xs pf]
    exact .prod _ (tag_mem d pos p hp pf) _ ih

private def Sem (d : Machine T M U Q) (rs : List (Rule N T)) (root : N) :
    Slot (Name N T Q k) U→Tuple U→Prop
  | .literal u,xs => xs=single [u]
  | .name none,xs => ∃w : List M,RawLanguage rs root (w.map d.plain) ∧ d.accept (run d.step d.initial w) ∧ d.write w=xs 0
  | .name (some (s,pf)),xs => ∃ys,Marked rs d.plain s ys ∧ profile d.step ys=pf ∧ d.yields ys=xs

private theorem token_sem (m : M) : ∀ (args : Fin (tokenRule (N := N) (k := k) d.step d.plain d.output m).n→Tuple U),
    (∀i,Sem (k := k) d rs root ((tokenRule d.step d.plain d.output m).child i) (args i)) →
    Sem (k := k) d rs root (.name (tokenRule d.step d.plain d.output m).head) ((tokenRule (N := N) (k := k) d.step d.plain d.output m).eval args) := by
  unfold tokenRule
  cases e : d.output m with
  | none =>
    intro args _
    refine ⟨single [m],.literal m,rfl,?_⟩
    rw [empty_result,yields_single]; simp [Machine.write,e]
  | some u =>
    intro args ih
    have eq : args 0=single [u] := ih 0
    refine ⟨single [m],.literal m,rfl,?_⟩
    rw [unary_result,yields_single,eq]; simp [Machine.write,e,single]

theorem generated_sound (cap : ∀p∈rs,RuleBound k p) {s : Slot (Name N T Q k) U} {xs : Tuple U}
    (der : Raw (d.rules rs root pos) s xs) : Sem d rs root s xs := by
  induction der with
  | literal u => rfl
  | prod π hm args _ ih =>
    rcases List.mem_append.mp hm with first | last
    · rcases List.mem_append.mp first with rt | tk
      · obtain ⟨pf,mem,rfl⟩ := List.mem_map.mp rt
        have ok := (List.mem_filter.mp mem).2
        obtain ⟨ys,marked,same,eq⟩ := ih 0
        refine ⟨ys 0,⟨mapped d.plain ys,projection marked,rfl⟩,?_,?_⟩
        · have a := congrFun (congrFun same ⟨0,pos⟩) d.initial
          change run d.step d.initial (ys 0)=_ at a
          rw [a]; simpa using ok
        · change d.write (ys 0)=((unary _ _).eval args) 0
          rw [unary_result]; exact congrFun eq 0
      · obtain ⟨m,_,rfl⟩ := List.mem_map.mp tk
        exact token_sem d m args ih
    · obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp last
      obtain ⟨pf,_,rfl⟩ := List.mem_map.mp mem
      let ys : Fin p.n→Tuple M := fun i => (ih i).choose
      have marked (i) : Marked rs d.plain (p.child i) (ys i) := (ih i).choose_spec.1
      have eq : (fun i => profile d.step (ys i))=pf := funext (fun i => (ih i).choose_spec.2.1)
      have same : (fun i => d.yields (ys i))=args := funext (fun i => (ih i).choose_spec.2.2)
      refine ⟨rows p ys,.prod p hp ys marked,?_,?_⟩
      · rw [profile_rows d.step p (cap p hp),eq]
      · rw [yield_rows d p ys pf,same]

/-- Exact language equality for nondeleting letter refinement, deterministic
finite-state restriction and a terminating letter-to-letter-or-empty map. -/
theorem transduction_exact (wf : ∀p∈rs,p.Linear ∧ RuleBound k p) (word : List U) :
    RawLanguage (d.rules rs root pos) none word ↔
    ∃w : List M, RawLanguage rs root (w.map d.plain) ∧ d.accept (run d.step d.initial w) ∧ d.write w=word := by
  constructor
  · rintro ⟨xs,der,rfl⟩
    exact generated_sound d pos (fun p hp => (wf p hp).2) der
  · rintro ⟨w,orig,admit,rfl⟩
    obtain ⟨xs,raw,eq⟩ := root_lift d.lift d.section_ (fun p hp => (wf p hp).1) w orig
    let pf : Profile k Q := profile d.step xs
    have ok : d.accept (pf ⟨0,pos⟩ d.initial) := by simpa [pf,profile,eq] using admit
    let p := rootRule (T := T) (U := U) root pf
    have mem : p∈d.rules rs root pos := root_mem d pos pf ok
    have out := Raw.prod p mem (fun _ => d.yields xs) (fun _ => generate_marked d pos (fun p hp => (wf p hp).2) raw)
    refine ⟨_,out,?_⟩
    change ((unary _ _).eval _) 0=d.write w
    rw [unary_result]; exact congrArg d.write eq

end WellNestedWordProblem.SurfaceMCFG.Recoding
