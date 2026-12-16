import ThreeTreeSpelling

/-! Splitting a marked spelling at its predetermined block boundaries.
No endpoint information is lost when b/B padding is discarded. -/

namespace WellNestedWordProblem.ThreeTree
namespace Witness
open WellNestedWordProblem.ThreeTree.Scanner WellNestedWordProblem.ThreeTree.Grammar

theorem flat_eq {l : List α} {f g : α→List β} (eq : ∀e∈l,f e=g e) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, eq a (by simp), ih (fun e he => eq e (by simp [he]))]

abbrev Tape := List (Letter×Bool)

def run (a : Letter) (bits : List Bool) : Tape := bits.map (fun b => (a,b))

structure Row where
  pre : List Bool
  core : List Bool
  post : List Bool

def Row.tape (e : Event) (r : Row) : Tape :=
  run (.b false) r.pre ++ run (unit e) r.core ++ run (.b true) r.post

def Row.shaped (h N : Nat) (e : Event) (r : Row) : Prop :=
  r.pre.length=level h e ∧ r.core.length=amount h N e ∧ r.post.length=level h e

private theorem const_decode (a : Letter) (n : Nat) (w : Tape) (words : w.map Prod.fst=List.replicate n a) :
    (w.map Prod.snd).length=n ∧ run a (w.map Prod.snd)=w := by
  have data := List.eq_replicate_iff.mp words
  constructor
  · simpa using data.1
  · rw [run,List.map_map]
    apply Eq.trans _ (List.map_id (l := w))
    apply List.map_congr_left
    intro t ht
    have f := data.2 t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)
    cases t; simp_all

private theorem decode_one {h N : Nat} {e : Event} {w : Tape} (words : w.map Prod.fst=spell h N e) :
    ∃ r : Row, r.shaped h N e ∧ r.tape e=w := by
  obtain ⟨left,post,rfl,core,t⟩ := List.map_eq_append_iff.mp words
  obtain ⟨pre,mid,rfl,p,m⟩ := List.map_eq_append_iff.mp core
  obtain ⟨pl,pe⟩ := const_decode _ _ _ p
  obtain ⟨ml,me⟩ := const_decode _ _ _ m
  obtain ⟨tl,te⟩ := const_decode _ _ _ t
  exact ⟨⟨_,_,_⟩,⟨pl,ml,tl⟩,by simp [Row.tape,pe,me,te]⟩

structure Rows (h N : Nat) (w : Tape) where
  row : Event→Row
  shaped : ∀e∈testEvents h, (row e).shaped h N e
  tape : (testEvents h).flatMap (fun e => (row e).tape e)=w

theorem decode (h N : Nat) (w : Tape) (words : w.map Prod.fst=word h N) : Nonempty (Rows h N w) := by
  have keys (l : List Event) (nd : l.Nodup) (tape : Tape)
      (rest : tape.map Prod.fst=l.flatMap (spell h N)) :
      ∃ f : Event→Row, (∀e∈l, (f e).shaped h N e) ∧ l.flatMap (fun e => (f e).tape e)=tape := by
    induction l generalizing tape with
    | nil =>
      have eq : tape=[] := List.map_eq_nil_iff.mp rest
      exact ⟨fun _ => ⟨[],[],[]⟩,by simp,eq.symm⟩
    | cons a l ih =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨u,v,rfl,gu,gv⟩ := List.map_eq_append_iff.mp rest
      obtain ⟨r,shape,ru⟩ := decode_one gu
      obtain ⟨f,fs,fv⟩ := ih nd v gv
      let g := fun e => if e=a then r else f e
      have tail (e : Event) (he : e∈l) : g e=f e := by have ne : e≠a := fun eq => fresh (eq ▸ he); simp [g,ne]
      refine ⟨g,?_,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with eq|he
        · subst e; simpa [g] using shape
        · rw [tail e he]; exact fs e he
      · simp only [List.flatMap_cons]
        have same : l.flatMap (fun e => (g e).tape e)=l.flatMap (fun e => (f e).tape e) :=
          flat_eq (fun e he => by rw [tail e he])
        simp [g, same, fv, ru] at *
  obtain ⟨f,fs,ft⟩ := keys (testEvents h) (test_distinct h) w words
  exact ⟨⟨f,fs,ft⟩⟩

def toBlock : List Bool→Block
  | [] => ⟨false,[]⟩
  | x::xs => ⟨x,xs⟩

theorem bits_of_nonempty {l : List Bool} (h : l≠[]) : (toBlock l).bits=l := by cases l <;> simp_all [toBlock,Block.bits]

def gates (f : Event→Row) (b : Nat) : Gates where
  down v := toBlock (f ⟨b,v,.down⟩).core
  up v := toBlock (f ⟨b,v,.up⟩).core
  leaf v := toBlock (f ⟨b,v,.central⟩).core

def eventBlock (f : Event→Row) (e : Event) : Block := toBlock (f e).core

theorem amount_pos (h : Nat) {N : Nat} (pn : 0<N) (e : Event) : 0<amount h N e := by
  unfold amount
  split
  · apply Nat.mul_pos pn
    split <;> exact Nat.pow_pos (by decide)
  · exact pn

theorem Rows.bits {h N w} (R : Rows h N w) (pn : 0<N) {e : Event} (he : e∈testEvents h) :
    (eventBlock R.row e).bits=(R.row e).core := by
  apply bits_of_nonempty
  have n := (R.shaped e he).2.1
  have p := amount_pos h pn e
  intro eq; simp [eq] at n; omega

theorem Rows.block_length {h N w} (R : Rows h N w) (pn : 0<N) {e : Event} (he : e∈testEvents h) :
    (eventBlock R.row e).length=amount h N e := by rw [Block.length,R.bits pn he]; exact (R.shaped e he).2.1

theorem Rows.block_chosen {h N w} (R : Rows h N w) (pn : 0<N) {e : Event} (he : e∈testEvents h) :
    (eventBlock R.row e).chosen=nsum (R.row e).core bit := by rw [Block.chosen,R.bits pn he]

theorem block_contour (f : Event→Row) (b h : Nat) (v : Vertex) :
    (events b h v).flatMap (fun e => (eventBlock f e).bits) = (gates f b).inside b h v := by
  induction h generalizing v with
  | zero => simp [events,Gates.inside,gates,eventBlock]
  | succ h ih =>
    rw [events, List.flatMap_assoc, Gates.inside]
    apply flat_eq
    intro i _
    simp [gates,eventBlock,List.append_assoc]
    exact ih (i::v)

theorem Row.core_sub (r : Row) (e : Event) : r.core.Sublist ((r.tape e).map Prod.snd) := by
  have projection (a : Letter) (l : List Bool) : (run a l).map Prod.snd=l := by simp [run,List.map_map,Function.comp_def]
  simp only [Row.tape, List.map_append, projection]
  exact (List.sublist_append_right r.pre r.core).trans (List.sublist_append_left _ _)

private theorem flat_sub {l : List α} {f g : α→List β} (sub : ∀e∈l, (f e).Sublist (g e)) :
    (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact .slnil
  | cons a l ih => exact (sub a (by simp)).append (ih (fun e he => sub e (by simp [he])))

theorem Rows.switches {h N w} (R : Rows h N w) (pn : 0<N) (b : Nat) (tree : b=2 ∨ b=3) :
    (gates R.row b).cost b h [] ≤ walkCost false (w.map Prod.snd) false + 2 := by
  have inTest : (events b h []).Sublist (testEvents h) := by rcases tree with rfl|rfl; exact List.sublist_append_left ..; exact List.sublist_append_right ..
  have sub := flat_sub (l := events b h []) (f := fun e => (eventBlock R.row e).bits) (g := fun e => ((R.row e).tape e).map Prod.snd)
    (fun e he => (R.bits pn (inTest.subset he)) ▸ (R.row e).core_sub e)
  have ext : ((events b h []).flatMap (fun e => ((R.row e).tape e).map Prod.snd)).Sublist
      ((testEvents h).flatMap (fun e => ((R.row e).tape e).map Prod.snd)) := by
    unfold testEvents; rw [List.flatMap_append]; rcases tree with rfl|rfl
    · exact List.sublist_append_left ..
    · exact List.sublist_append_right ..
  have whole := sub.trans ext
  rw [block_contour] at whole
  have projected : (testEvents h).flatMap (fun e => ((R.row e).tape e).map Prod.snd)=w.map Prod.snd := by
    apply Eq.trans _ (congrArg (List.map Prod.snd) R.tape)
    rw [List.map_flatMap]
  rw [projected] at whole
  let c := (gates R.row b).inside b h []
  let x := ((gates R.row b).down []).last
  let y := ((gates R.row b).up []).first
  have a := initial_change x false y c
  have f : walkCost false c y ≤ walkCost false c false + 1 := by
    have t := jump_le_one (finish false c) y
    unfold walkCost
    omega
  have bound := sublist_switches whole false false
  have t := jump_le_one x false
  change walkCost x c y ≤ _
  change walkCost false c false ≤ _ at bound
  omega

end Witness
end WellNestedWordProblem.ThreeTree
