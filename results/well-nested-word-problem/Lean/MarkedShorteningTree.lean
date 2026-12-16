import Std

/-! Bounded local surgery in finite, arbitrarily branching derivation trees.
A colour may encode the nonterminal together with the visible terminal
endpoints. Local weight counts letters contributed by the rule itself. -/
namespace WellNestedWordProblem.MarkedShorteningTree

inductive Tree (σ : Type) (a b : Nat) where
  | node (colour : σ) (own : Fin (a+1)) (arity : Nat) (bound : arity ≤ b)
      (child : Fin arity → Tree σ a b)

def Tree.color : Tree σ a b → σ
  | .node c _ _ _ _ => c

def mass : Tree σ a b → Nat
  | .node _ w n _ f => w.val + ((List.finRange n).map fun i => mass (f i)).sum

inductive Below : Tree σ a b → Tree σ a b → Prop where
  | refl (t) : Below t t
  | under {u : Tree σ a b} {c w n bound f} (i : Fin n) (h : Below u (f i)) :
      Below u (.node c w n bound f)

theorem Below.trans {x y z : Tree σ a b} (hxy : Below x y) (hyz : Below y z) :
    Below x z := by
  induction hyz with
  | refl => exact hxy
  | under i _ ih => exact .under i ih

private theorem sum_bound {s : List Nat} {l : Nat} (h : ∀ x ∈ s, x ≤ l) :
    s.sum ≤ s.length*l := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Descend until no child exceeds the chosen threshold. -/
theorem first_crossing (t : Tree σ a b) (l : Nat) (large : l < mass t) :
    ∃ u, Below u t ∧ l < mass u ∧ mass u ≤ a+b*l := by
  induction t with
  | node c w n bn f ih =>
    by_cases h : ∃ i, l < mass (f i)
    · obtain ⟨i,hi⟩ := h
      obtain ⟨u,hu,hlo,hhi⟩ := ih i hi
      exact ⟨u,.under i hu,hlo,hhi⟩
    · refine ⟨_,.refl _,large,?_⟩
      have hs := sum_bound (s := (List.finRange n).map fun i => mass (f i)) (l := l)
        (by
          intro j hj
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
          exact Nat.le_of_not_gt (fun hi => h ⟨i,hi⟩))
      simp only [List.length_map, List.length_finRange] at hs
      have hnb := Nat.mul_le_mul_right l bn
      have hw := w.isLt
      simp only [mass]
      omega

def cap (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a + b * cap a b n

private theorem cap_mono (a b n : Nat) : cap a b n ≤ cap a b (n+1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ j hj => exact Nat.add_le_add_left (Nat.mul_le_mul_left b hj) a

private theorem chain (t : Tree σ a b) (n : Nat) (large : cap a b n < mass t) :
    ∃ nodes : List (Tree σ a b), nodes.length = n ∧
      nodes.Pairwise (fun x y => Below y x ∧ mass y < mass x) ∧
      ∀ u ∈ nodes, Below u t ∧ 0 < mass u ∧ mass u ≤ cap a b n := by
  induction n generalizing t with
  | zero => exact ⟨[],rfl,.nil,by simp⟩
  | succ n ih =>
    have mono := cap_mono a b n
    obtain ⟨top,ht,hlo,hhi⟩ := first_crossing t (cap a b n) (by omega)
    obtain ⟨tail,len,rank,inside⟩ := ih top hlo
    refine ⟨top :: tail,by simp [len],.cons ?_ rank,?_⟩
    · intro u hu
      obtain ⟨sub,_,small⟩ := inside u hu
      exact ⟨sub, by omega⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hm
      · exact ⟨ht, by omega, hhi⟩
      · obtain ⟨sub,pos,small⟩ := inside u hm
        exact ⟨sub.trans ht,pos,Nat.le_trans small mono⟩

/-- All weights in the selected surgery are bounded independently of the
length of the root output. Zero-weight nodes and arbitrarily long unary
chains are allowed. -/
theorem bounded_repeat (t : Tree σ a b) (colours : List σ)
    (cover : ∀ u, Below u t → u.color ∈ colours)
    (large : cap a b (colours.length+1) < mass t) :
    ∃ upper lower, Below upper t ∧ Below lower upper ∧
      upper.color = lower.color ∧ 0 < mass lower ∧
      mass lower < mass upper ∧ mass upper ≤ cap a b (colours.length+1) := by
  classical
  obtain ⟨nodes,hlen,hchain,hlim⟩ := chain t (colours.length+1) large
  apply Classical.byContradiction
  intro missing
  have nd : (nodes.map Tree.color).Nodup := by
    apply List.pairwise_map.mpr
    apply hchain.imp_of_mem
    intro u v hu hv pair eq
    obtain ⟨sub,_,capU⟩ := hlim u hu
    exact missing ⟨u,v,sub,pair.1,eq,(hlim v hv).2.1,pair.2,capU⟩
  have inc : nodes.map Tree.color ⊆ colours := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    exact cover u (hlim u hu).1
  have card := nd.length_le_of_subset inc
  simp only [List.length_map,hlen] at card
  omega

#print axioms bounded_repeat
end WellNestedWordProblem.MarkedShorteningTree
