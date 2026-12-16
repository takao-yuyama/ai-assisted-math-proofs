import WNPlaneForestGrid
import WNPlanePowerProgression
import Mathlib.Data.List.NodupEquivFin

/-! Bracketed finite ordered trees, polynomial word evaluation of their
subtrees, and the commensurator tests obtained from a sparse grid. -/
namespace WNPlane.Forest
open GridConjugation ForestGrid Transversal WellNestedWordProblem.Geometry.Itineraries
open MullerSchupp.ParentCosets (conj E)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {I L G : Type} [Group G]

inductive Tree (I L : Type) where
  | leaf (j:L)
  | node (i:I) (children : List (Tree I L))
deriving Inhabited

mutual
def tokens : Tree I L → List (Token I L)
  | .leaf j => [.leaf j]
  | .node i cs => .enter i :: forestTokens cs ++ [.exit i]
def forestTokens : List (Tree I L) → List (Token I L)
  | [] => []
  | c::cs => tokens c ++ forestTokens cs
end

def root (a : I→G) (b : L→G) : Tree I L→G
  | .leaf j => b j
  | .node i _ => a i

def leaves (c : Tree I L) : List L := (tokens c).filterMap (fun | .leaf j => some j | _ => none)

theorem forest_is_flat (cs : List (Tree I L)) : forestTokens cs=cs.flatMap tokens := by
  induction cs with | nil => rfl | cons c cs ih => simp [forestTokens,ih]

theorem leaves_node (i : I) (cs : List (Tree I L)) :
    leaves (.node i cs)=cs.flatMap leaves := by
  simp only [leaves,tokens,List.filterMap_cons,List.filterMap_append,List.filterMap_nil,List.append_nil]
  rw [forest_is_flat]
  induction cs with | nil => rfl | cons c cs ih => simp [ih,leaves]

def Contains (small large : List (Token I L)) : Prop := ∃pre post,large=pre++small++post

theorem Contains.trans {u v w : List (Token I L)} (uv : Contains u v) (vw : Contains v w) : Contains u w := by
  obtain ⟨a,b,rfl⟩ := uv
  obtain ⟨c,d,rfl⟩ := vw
  exact ⟨c++a,b++d,by simp [List.append_assoc]⟩

theorem listed {c : Tree I L} {cs : List (Tree I L)} (hc : c∈cs) : Contains (tokens c) (forestTokens cs) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hc
  exact ⟨forestTokens l,forestTokens r,by simp [forest_is_flat,List.append_assoc]⟩

theorem child {c : Tree I L} {cs : List (Tree I L)} (i : I) (hc : c∈cs) : Contains (tokens c) (tokens (.node i cs)) :=
  (listed hc).trans ⟨[.enter i],[.exit i],rfl⟩

theorem value_children (a : I→G) (b : L→G) (u : I→ℕ) (f : L→ℕ) (cs : List (Tree I L)) :
    value a b u f (forestTokens cs)=(cs.map (fun c => value a b u f (tokens c))).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change ((tokens c++forestTokens cs).map (term a b u f)).prod=(_*_ : G)
    rw [List.map_append,List.prod_append]
    exact congrArg (_ * ·) ih

theorem value_node (a : I→G) (b : L→G) (u : I→ℕ) (f : L→ℕ) (i : I) (cs : List (Tree I L)) :
    value a b u f (tokens (.node i cs))=conj (a i^u i) (value a b u f (forestTokens cs)) := by
  simp only [value,tokens,List.map_cons,List.map_append,List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,term,mul_one]
  rfl

private def polynomialAtom (a : I→G) (b : L→G) (u : I→ℕ) (N : ℕ) (e : L→ℕ) : Token I L→List (Atom G Unit)
  | .enter i => [.constant (a i^u i)]
  | .exit i => [.constant (a i^u i)⁻¹]
  | .leaf j => [.constant (b j^N),.power (b j^e j) ()]

def word (a : I→G) (b : L→G) (u : I→ℕ) (N : ℕ) (e : L→ℕ) (c : Tree I L) :=
  (tokens c).flatMap (polynomialAtom a b u N e)

theorem eval_word (a : I→G) (b : L→G) (u : I→ℕ) (N : ℕ) (e : L→ℕ) (c : Tree I L) (t : ℕ) :
    polynomial (word a b u N e c) t=value a b u (fun j => N+t*e j) (tokens c) := by
  have one (p : Token I L) :
      read (val (fun _ => t)) (polynomialAtom a b u N e p)=term a b u (fun j => N+t*e j) p := by
    cases p with
    | enter i|exit i => exact mul_one _
    | leaf j =>
      change b j^N*(MullerSchupp.ParentCosets.pow (b j^e j) t*1)=b j^(N+t*e j)
      rw [natPow_project,mul_one,←pow_mul,Nat.mul_comm t,pow_add]
  have all (l : List (Token I L)) : read (val (fun _ => t)) (l.flatMap (polynomialAtom a b u N e)) =
      (l.map (term a b u (fun j => N+t*e j))).prod := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons,MullerSchupp.GrammarDifferences.read_append,one,List.map_cons,List.prod_cons]
      exact congrArg (_ * ·) ih
  exact all (tokens c)

theorem no_other_marker (pre body post : List (Token I L)) (i : I)
    (nd : (pre++(Token.enter i::body++[Token.exit i])++post).Nodup) :
    ∀p∈pre++body++post,p≠.enter i ∧ p≠.exit i := by
  have h : (pre++ (.enter i :: (body++(.exit i ::post)))).Nodup := by simpa [List.append_assoc] using nd
  obtain ⟨_,tail,dis⟩ := List.nodup_append.mp h
  obtain ⟨notOpen,rest⟩ := List.nodup_cons.mp tail
  obtain ⟨_,last,between⟩ := List.nodup_append.mp rest
  have notClose := (List.nodup_cons.mp last).1
  intro p hp
  rw [List.append_assoc] at hp
  rcases List.mem_append.mp hp with hpre|hs
  · exact ⟨dis p hpre (.enter i) (by simp),dis p hpre (.exit i) (by simp)⟩
  · rcases List.mem_append.mp hs with hbody|hpost
    · exact ⟨fun eq => notOpen (List.mem_append_left _ (eq ▸ hbody)),between p hbody (.exit i) (by simp)⟩
    · exact ⟨fun eq => notOpen (List.mem_append_right _ (List.mem_cons_of_mem _ (eq ▸ hpost))),fun eq => notClose (eq ▸ hpost)⟩

theorem grid_gates (a : I→G) (b : L→G) (whole : List (Token I L)) (nd : whole.Nodup)
    (u : I→ℕ) (f : L→ℕ) (one : value a b u f whole=1)
    (changes : ∀i:I,∃v:I→ℕ,u i≠v i ∧ (∀j,j≠i→u j=v j) ∧ value a b v f whole=1)
    (i : I) (cs : List (Tree I L)) (sub : Contains (tokens (.node i cs)) whole) :
    E (a i) (value a b u f (tokens (.node i cs))) := by
  obtain ⟨pre,post,rfl⟩ := sub
  obtain ⟨v,at_i,off,unit⟩ := changes i
  rw [value_node]
  apply isolated_node a b u v f i at_i off pre (forestTokens cs) post
  · exact no_other_marker _ _ _ _ nd
  · simpa [tokens,List.append_assoc] using one
  · simpa [tokens,List.append_assoc] using unit

#print axioms grid_gates
end WNPlane.Forest
