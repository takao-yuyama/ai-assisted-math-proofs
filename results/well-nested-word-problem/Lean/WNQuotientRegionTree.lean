import WNQuotientRegionWeights

/-! Completed regions form a rooted ordered tree, with one subtree per
port. A cut retains this tree, the actual boundary tuples and every
region's universally valid substitution rule. -/
namespace WellNestedWordProblem.Quotient.RegionTree
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionWeights
variable {N T : Type} {G : Grammar T N}

inductive Tree (G : Grammar T N) where
  | node (piece : Piece G) (children : List (Tree G))

def payload : Tree G→Piece G | .node p _ => p

mutual
def pieces : Tree G→List (Piece G)
  | .node p cs => p::forest cs
def forest : List (Tree G)→List (Piece G)
  | [] => []
  | t::ts => pieces t++forest ts
end

theorem forest_flat (ts : List (Tree G)) : forest ts=ts.flatMap pieces := by
  induction ts with | nil => rfl | cons t ts ih => simp [forest,ih]

inductive Valid : Tree G→Prop
  | node (p : Piece G) (cs : List (Tree G)) (names : cs.map (fun t => (payload t).root)=p.ports)
      (values : cs.map (fun t => output (payload t))=p.fills) (lower : ∀t∈cs,Valid t) : Valid (.node p cs)

structure Cut (G : Grammar T N) where
  top : Piece G
  children : List (Tree G)
  names : children.map (fun t => (payload t).root)=top.ports
  values : children.map (fun t => output (payload t))=top.fills
  typed : ∀t∈children,Valid t

def enclose (c : Cut G) : Tree G := .node c.top c.children
theorem sealed (c : Cut G) : Valid (enclose c) := .node _ _ c.names c.values c.typed
def reset (c : Cut G) : Cut G where
  top := boundary c.top.root (output c.top) (derives c.top)
  children := [enclose c]
  names := rfl
  values := rfl
  typed := by intro t ht; obtain rfl := List.mem_singleton.mp ht; exact sealed c

def assemble (p : Rule T N) (hp : p∈G.rules) (cs : List (Cut G)) (heads : cs.map (fun c => c.top.root)=p.body) : Cut G where
  top := combine p hp (cs.map Cut.top) (by simpa [List.map_map,Function.comp_def] using heads)
  children := cs.flatMap Cut.children
  names := by simp only [List.map_flatMap,List.flatMap_map,combine]; exact List.flatMap_congr (fun c _ => c.names)
  values := by simp only [List.map_flatMap,List.flatMap_map,combine]; exact List.flatMap_congr (fun c _ => c.values)
  typed := by intro t ht; obtain ⟨c,_,mem⟩ := List.mem_flatMap.mp ht; exact c.typed t mem

theorem below_reset (c : Cut G) : forest (reset c).children=c.top::forest c.children := by simp [reset,enclose,forest,pieces]

theorem below_assemble (p : Rule T N) (hp : p∈G.rules) (cs : List (Cut G)) (h : cs.map (fun c => c.top.root)=p.body) :
    forest (assemble p hp cs h).children=cs.flatMap (fun c => forest c.children) := by
  simp [assemble,forest_flat,List.flatMap_assoc]

#print axioms sealed
#print axioms below_assemble
end WellNestedWordProblem.Quotient.RegionTree
