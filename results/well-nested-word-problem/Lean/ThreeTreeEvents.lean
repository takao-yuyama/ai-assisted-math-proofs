import ThreeTreeTrial

/-! Untyped block positions are named by their tree, vertex and orientation. Each
position occurs once; the two orientations of an edge share an address. -/

namespace WellNestedWordProblem.ThreeTree
namespace Witness

inductive Kind where | down | up | central
  deriving DecidableEq, Repr

structure Event where
  tree : Nat
  vertex : Vertex
  kind : Kind
  deriving DecidableEq, Repr

def events (b : Nat) : Nat→Vertex→List Event
  | 0,v => [⟨b,v,.central⟩]
  | h+1,v => (List.range b).flatMap (fun i =>
      ⟨b,i::v,.down⟩ :: (events b h (i::v) ++ [⟨b,i::v,.up⟩]))

def branch (b h : Nat) (v : Vertex) (i : Nat) : List Event :=
  ⟨b,i::v,.down⟩ :: (events b h (i::v) ++ [⟨b,i::v,.up⟩])

private theorem parent_suffix (i : Nat) (v : Vertex) : v <:+ i::v := ⟨[i],rfl⟩

theorem position (b h : Nat) (v : Vertex) (e : Event) (mem : e∈events b h v) :
    e.tree=b ∧ v <:+ e.vertex ∧ (e.vertex=v → e.kind=.central) := by
  induction h generalizing v with
  | zero =>
    have eq : e=⟨b,v,.central⟩ := by simpa [events] using mem
    subst e; exact ⟨rfl,List.suffix_refl _,fun _ => rfl⟩
  | succ h ih =>
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp mem
    change e∈branch b h v i at hi
    simp only [branch,List.mem_cons,List.mem_append,List.not_mem_nil, or_false] at hi
    rcases hi with eq|(mid|eq)
    · subst e; exact ⟨rfl,parent_suffix _ _,fun same => by have := congrArg List.length same; simp at this⟩
    · obtain ⟨same,suf,_⟩ := ih (i::v) mid
      refine ⟨same,(parent_suffix i v).trans suf,?_⟩
      intro eq
      have less := suf.length_le
      simp [eq] at less; omega
    · subst e; exact ⟨rfl,parent_suffix _ _,fun same => by have := congrArg List.length same; simp at this⟩

private theorem branch_suffix {b h i : Nat} {v : Vertex} {e : Event} (mem : e∈branch b h v i) :
    i::v <:+ e.vertex := by
  simp only [branch,List.mem_cons,List.mem_append,List.not_mem_nil, or_false] at mem
  rcases mem with eq|(m|eq)
  · subst e; exact List.suffix_refl _
  · exact (position b h (i::v) e m).2.1
  · subst e; exact List.suffix_refl _

theorem distinct (b h : Nat) (v : Vertex) : (events b h v).Nodup := by
  induction h generalizing v with
  | zero => simp [events]
  | succ h ih =>
    change ((List.range b).flatMap (branch b h v)).Nodup
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      have absent (k : Kind) (notLeaf : k≠.central) : (⟨b,i::v,k⟩ : Event)∉events b h (i::v) := by
        intro mem
        exact notLeaf ((position b h (i::v) _ mem).2.2 rfl)
      change (branch b h v i).Nodup
      unfold branch
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_,ih (i::v),by simp,?_⟩
      · simp [absent .down (by decide)]
      · intro x hx y hy
        have eq : y=⟨b,i::v,.up⟩ := by simpa using hy
        subst y
        intro e; subst x; exact absent .up (by decide) hx
    · apply (List.nodup_range (n := b)).imp
      intro i j diff x hx y hy same
      subst y
      have si := branch_suffix hx
      have sj := branch_suffix hy
      have eq := (List.suffix_of_suffix_length_le si sj (by simp)).eq_of_length (by simp)
      exact diff (List.cons.inj eq).1

def testEvents (h : Nat) := events 2 h [] ++ events 3 h []

theorem test_distinct (h : Nat) : (testEvents h).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨distinct _ _ _,distinct _ _ _,?_⟩
  intro x hx y hy eq
  subst y
  have a := (position _ _ _ _ hx).1
  have b := (position _ _ _ _ hy).1
  omega

def addresses (h : Nat) := (testEvents h).map (fun e => (e.tree,e.vertex))
def address (h b : Nat) (v : Vertex) : Nat := (addresses h).idxOf (b,v)

theorem address_inj {h : Nat} {e f : Event} (he : e∈testEvents h) (hf : f∈testEvents h)
    (eq : address h e.tree e.vertex=address h f.tree f.vertex) : e.tree=f.tree ∧ e.vertex=f.vertex := by
  let l := addresses h
  have me : (e.tree,e.vertex)∈l := List.mem_map.mpr ⟨e,he,rfl⟩
  have mf : (f.tree,f.vertex)∈l := List.mem_map.mpr ⟨f,hf,rfl⟩
  have le := List.idxOf_lt_length_iff.mpr me
  have lf := List.idxOf_lt_length_iff.mpr mf
  change l.idxOf _=l.idxOf _ at eq
  have E := List.getElem_idxOf le
  have F := List.getElem_idxOf lf
  have g : (e.tree,e.vertex)=(f.tree,f.vertex) := E.symm.trans ((getElem_congr rfl eq le).trans F)
  exact Prod.mk.inj g

/-- Natural order along a path is reversed in the encoded vertex. -/
theorem edge_exists (b h : Nat) (v p : Vertex) (good : valid b p=true) (short : p.length≤h) (nonempty : p≠[])
    (k : Kind) (edge : k=.down ∨ k=.up) : (⟨b,p.reverse++v,k⟩ : Event)∈events b h v := by
  induction h generalizing v p with
  | zero => have e : p=[] := List.length_eq_zero_iff.mp (by omega); exact (nonempty e).elim
  | succ h ih =>
    cases p with
    | nil => exact (nonempty rfl).elim
    | cons i p =>
      have gi : i<b ∧ valid b p=true := by simpa [valid] using good
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_range.mpr gi.1,?_⟩
      by_cases e : p=[]
      · subst p; rcases edge with rfl|rfl <;> simp
      · have len : p.length≤h := by simp at short; omega
        have here := ih (i::v) p gi.2 len e
        apply List.mem_cons_of_mem
        apply List.mem_append_left
        simpa [List.reverse_cons,List.append_assoc] using here

theorem leaf_exists (b h : Nat) (v p : Vertex) (good : valid b p=true) (len : p.length=h) :
    (⟨b,p.reverse++v,.central⟩ : Event)∈events b h v := by
  induction h generalizing v p with
  | zero => have e := List.length_eq_zero_iff.mp len; simp [e,events]
  | succ h ih =>
    cases p with
    | nil => simp at len
    | cons i p =>
      have gi : i<b ∧ valid b p=true := by simpa [valid] using good
      apply List.mem_flatMap.mpr
      refine ⟨i,List.mem_range.mpr gi.1,List.mem_cons_of_mem _ (List.mem_append_left _ ?_)⟩
      have here := ih (i::v) p gi.2 (by simp at len; exact len)
      simpa [List.reverse_cons,List.append_assoc] using here

theorem root_edge {b h : Nat} {v : Vertex} (good : valid b v=true) (short : v.length≤h) (ne : v≠[])
    (k : Kind) (ek : k=.down ∨ k=.up) : (⟨b,v,k⟩ : Event)∈events b h [] := by
  have V : valid b v.reverse=true := by simpa [valid] using good
  have mem := edge_exists b h [] v.reverse V (by simpa) (by intro e; apply ne; simpa using congrArg List.reverse e) k ek
  simpa using mem

theorem root_leaf {b h : Nat} {v : Vertex} (good : valid b v=true) (len : v.length=h) :
    (⟨b,v,.central⟩ : Event)∈events b h [] := by
  have V : valid b v.reverse=true := by simpa [valid] using good
  simpa using leaf_exists b h [] v.reverse V (by simpa)

end Witness
end WellNestedWordProblem.ThreeTree
