import SurfaceMCFGTransduction
import HeadInverseHom

/-! A finite marker automaton for the inverse of a nonerasing word morphism.
A first letter names the full codeword. Continuation letters must consume
the prescribed suffix before another codeword can be started. -/
namespace WellNestedWordProblem.SurfaceMCFG.Inverse
open WellNestedWordProblem.SurfaceMCFG.Recoding
open MullerSchupp.HeadInverseHom (values suffixes self_suffix tail_suffix)
open WellNestedWordProblem.WellNestedInsertion (Rule RawLanguage)
open WellNestedWordProblem.ThreeTree.Grammar (RuleBound)

inductive Marker (T U : Type) where
  | dummy (x : T) | start (x : U) | cont (x : T)

def plain (h : U→List T) (ne : ∀u,h u≠[]) : Marker T U→T
  | .dummy x | .cont x => x
  | .start u => (h u).head (ne u)

def out : Marker T U→Option U
  | .dummy _ | .cont _ => none
  | .start u => some u

noncomputable def next (h : U→List T) (q : Option (List T)) (m : Marker T U) : Option (List T) := open Classical in
  match q,m with
  | some [],.start u => some (h u).tail
  | some (t::v),.cont s => if t=s then some v else none
  | _,_ => none

def states (us : List U) (h : U→List T) := none :: (values us h).map some
abbrev State (us : List U) (h : U→List T) := {v : Option (List T) // v∈states us h}

theorem idle_mem : some []∈states us h := by simp [states,values]
theorem dead_mem : none∈states us h := by simp [states]
theorem pending_mem (v : List T) : some v∈states us h ↔ v∈values us h := by simp [states]
theorem tail_mem {x : T} {xs : List T} (hxs : x::xs∈values us h) : xs∈values us h := by
  rcases List.mem_cons.mp hxs with bad | mem
  · cases bad
  · obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp mem
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,hu,tail_suffix _ mem⟩)

theorem preserves {us : List U} (full : ∀u,u∈us) (h : U→List T) (ne : ∀u,h u≠[]) (q : State us h) (m : Marker T U) :
    next h q.val m∈states us h := by
  obtain ⟨q,ok⟩ := q
  cases q with
  | none => cases m <;> exact dead_mem
  | some xs =>
    cases xs with
    | nil =>
      cases m with
      | dummy | cont => exact dead_mem
      | start u =>
        apply (pending_mem _).mpr
        cases eq : h u with
        | nil => exact False.elim (ne u eq)
        | cons a v =>
          have mem : a::v∈values us h := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u,full u,eq ▸ self_suffix _⟩)
          simpa [next,eq] using tail_mem mem
    | cons a v =>
      cases m with
      | dummy | start => exact dead_mem
      | cont b =>
        by_cases e : a=b
        · simpa [next,e] using (pending_mem _).mpr (tail_mem ((pending_mem _).mp ok))
        · simpa [next,e] using (dead_mem (us := us) (h := h))

def marks (ts : List T) (us : List U) := ts.map Marker.dummy ++ us.map Marker.start ++ ts.map Marker.cont

noncomputable def machine (ts : List T) (us : List U) (ht : ∀t,t∈ts) (hu : ∀u,u∈us)
    (h : U→List T) (ne : ∀u,h u≠[]) : Machine T (Marker T U) U (State us h) where
  plain := plain h ne
  lift := Marker.dummy
  section_ _ := rfl
  output := out
  step q m := ⟨next h q.val m,preserves hu h ne q m⟩
  initial := ⟨some [],idle_mem⟩
  accept q := q.val=some []
  states := (states us h).attach
  state_full t := List.mem_attach _ t
  marks := marks ts us
  mark_full m := by cases m <;> simp [marks,ht,hu]

def spelled (h : U→List T) (u : U) : List (Marker T U) := .start u :: (h u).tail.map Marker.cont
def emit (w : List (Marker T U)) := w.flatMap (fun m => (out m).toList)

theorem headTail (l : List T) (ne : l≠[]) : l.head ne :: l.tail=l := by cases l with | nil => exact False.elim (ne rfl) | cons _ _ => rfl

theorem spell_plain (h : U→List T) (ne : ∀u,h u≠[]) (w : List U) :
    (w.flatMap (spelled h)).map (plain h ne)=w.flatMap h := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    simp [spelled,ih,plain,List.map_map,Function.comp_def]
    exact congrArg (· ++ w.flatMap h) (headTail _ _)

theorem spell_out (h : U→List T) (w : List U) : emit (w.flatMap (spelled h))=w := by
  have silent (s : List T) : emit (s.map (Marker.cont (U := U)))=[] := by
    induction s with | nil => rfl | cons a s ih => exact ih
  induction w with
  | nil => rfl
  | cons u w ih =>
    simp only [List.flatMap_cons,emit,List.flatMap_append,spelled,List.flatMap_cons,out,Option.toList_some,
      List.singleton_append]
    exact congrArg (List.cons u) (by change emit ((h u).tail.map Marker.cont) ++ emit (w.flatMap (spelled h))=w; rw [silent,ih,List.nil_append])

theorem run_dead (h : U→List T) (w : List (Marker T U)) : run (next h) none w=none := by
  induction w with | nil => rfl | cons m w ih => cases m <;> exact ih

theorem run_cont (h : U→List T) (p : List T) : run (next h) (some p) (p.map Marker.cont)=some [] := by
  induction p with
  | nil => rfl
  | cons a p ih => simpa [run,next] using ih

theorem spell_run (h : U→List T) (w : List U) : run (next h) (some []) (w.flatMap (spelled h))=some [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.flatMap_cons,run,List.foldl_append,spelled,List.foldl_cons]
    change run (next h) (run (next h) (some (h a).tail) ((h a).tail.map Marker.cont)) _=_
    rw [run_cont]; exact ih

theorem edge (h : U→List T) (ne : ∀u,h u≠[]) (m : Marker T U) (p r : List T)
    (e : next h (some p) m=some r) : p ++ ((out m).toList.flatMap h) = plain h ne m :: r := by
  cases m with
  | dummy x => cases p <;> simp [next] at e
  | start u =>
    cases p with
    | nil => simp [next] at e; simp [out,plain,←e]
    | cons x xs => simp [next] at e
  | cont t =>
    cases p with
    | nil => simp [next] at e
    | cons a p =>
      by_cases b : a=t <;> simp [next,b] at e
      simp [out,plain,b,e]

theorem run_exact (h : U→List T) (ne : ∀u,h u≠[]) (w : List (Marker T U)) (p r : List T)
    (ok : run (next h) (some p) w=some r) :
    p ++ (emit w).flatMap h = w.map (plain h ne) ++ r := by
  induction w generalizing p with
  | nil => change some p=some r at ok; simpa [emit] using Option.some.inj ok
  | cons m w ih =>
    change run (next h) (next h (some p) m) w=some r at ok
    cases e : next h (some p) m with
    | none => rw [e,run_dead] at ok; cases ok
    | some v =>
      rw [e] at ok
      have one := edge h ne m p v e
      have later := ih _ ok
      simp only [emit,List.flatMap_cons,List.flatMap_append,List.map_cons,List.cons_append]
      change p ++ ((out m).toList.flatMap h ++ (emit w).flatMap h)=_
      rw [←List.append_assoc,one,List.cons_append,later]

theorem machine_run (ts : List T) (us : List U) (ht : ∀t,t∈ts) (hu : ∀u,u∈us)
    (h : U→List T) (ne : ∀u,h u≠[]) (q : State us h) (w : List (Marker T U)) :
    (run (machine ts us ht hu h ne).step q w).val=run (next h) q.val w := by
  induction w generalizing q with | nil => rfl | cons m w ih => exact ih _

def HasAt (k : Nat) (L : List T→Prop) : Prop :=
  ∃ (N : Type) (rs : List (Rule N T)) (root : N), 0<k ∧
    (∀p∈rs,p.Linear ∧ RuleBound k p) ∧ ∀w,RawLanguage rs root w ↔ L w

theorem inverse_nonempty {L : List T→Prop} (orig : HasAt k L)
    (ts : List T) (us : List U) (ht : ∀t,t∈ts) (hu : ∀u,u∈us)
    (h : U→List T) (ne : ∀u,h u≠[]) : HasAt k (fun w : List U => L (w.flatMap h)) := by
  obtain ⟨N,rs,root,pos,wf,lang⟩ := orig
  let d := machine ts us ht hu h ne
  refine ⟨_,d.rules rs root pos,none,pos,table_wf wf,fun w => ?_⟩
  change RawLanguage _ _ w ↔ L (w.flatMap h)
  rw [transduction_exact d pos wf,←lang]
  constructor
  · rintro ⟨m,derived,ok,same⟩
    change (run d.step d.initial m).val=some [] at ok
    rw [machine_run] at ok
    have eq := run_exact h ne m [] [] ok
    change emit m=w at same
    simp only [List.nil_append,List.append_nil,same] at eq
    exact eq.symm ▸ derived
  · intro derived
    let m := w.flatMap (spelled h)
    refine ⟨m,?_,?_,spell_out h w⟩
    · change RawLanguage rs root (m.map (plain h ne)); simpa [m,spell_plain] using derived
    · change (run d.step d.initial m).val=some []
      rw [machine_run]; exact spell_run h w

end WellNestedWordProblem.SurfaceMCFG.Inverse
