import WNPlaneForestIndices

/-! A concrete full branching tree, with separate fresh types of internal
and leaf positions at each height. Vertex indices are paired with the
child number at each descent. -/
namespace WNPlane.Forest
open GridConjugation
variable {I L J A : Type}

mutual
def relabel (f : I→J) (g : L→A) : Tree I L→Tree J A
  | .leaf j => .leaf (g j)
  | .node i cs => .node (f i) (relabeled f g cs)
def relabeled (f : I→J) (g : L→A) : List (Tree I L)→List (Tree J A)
  | [] => []
  | t::ts => relabel f g t :: relabeled f g ts
end

theorem relabeled_map (f : I→J) (g : L→A) (cs : List (Tree I L)) :
    relabeled f g cs=cs.map (relabel f g) := by
  induction cs with | nil => rfl | cons c cs ih => simp [relabeled,ih]

theorem tree_cases {P : Tree I L→Prop} (leaf : ∀j,P (.leaf j)) (node : ∀i cs,(∀c∈cs,P c)→P (.node i cs))
    (t : Tree I L) : P t := by
  refine Tree.rec (motive_1:=P) (motive_2:=fun cs => ∀d∈cs,P d) leaf node (by simp) ?_ t
  intro d ds hd hs x hx
  exact (List.mem_cons.mp hx).elim (fun e => e ▸ hd) (hs _)

theorem tokens_relabel (f : I→J) (g : L→A) (c : Tree I L) :
    tokens (relabel f g c)=(tokens c).map (rename f g) := by
  induction c using tree_cases with
  | leaf j => rfl
  | node i cs ih =>
    simp only [relabel,tokens,List.map_cons,List.map_append,List.map_nil,rename,List.cons_append,List.cons.injEq,true_and]
    congr 1
    simp only [forest_is_flat,relabeled_map,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr; intro d hd; exact ih d hd

theorem rename_injective {f : I→J} {g : L→A} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (rename f g) := by
  intro x y eq
  cases x <;> cases y <;> simp_all [rename,Function.Injective.eq_iff hf,Function.Injective.eq_iff hg]

@[reducible] def Nodes (k : ℕ) : ℕ→Type
  | 0 => Empty
  | d+1 => Option (Fin k × Nodes k d)
@[reducible] def Tips (k : ℕ) : ℕ→Type
  | 0 => Unit
  | d+1 => Fin k × Tips k d

instance finite_nodes (k d : ℕ) : Finite (Nodes k d) := by
  induction d with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ d ih => exact inferInstanceAs (Finite (Option (Fin k × Nodes k d)))

instance finite_tips (k d : ℕ) : Finite (Tips k d) := by
  induction d with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ d ih => exact inferInstanceAs (Finite (Fin k × Tips k d))

theorem tips_card (k d : ℕ) : Nat.card (Tips k d)=k^d := by
  induction d with
  | zero => simp [Tips]
  | succ d ih => simp [Tips,Nat.card_prod,ih,pow_succ']

def blockForest {I L : Type} (r : ℕ) (t : Tree I L) : List (Tree (Fin r×I) (Fin r×L)) :=
  (List.finRange r).map (fun j => relabel (Prod.mk j) (Prod.mk j) t)

def blocks (r : ℕ) (ts : List (Token I L)) : List (Token (Fin r×I) (Fin r×L)) :=
  (List.finRange r).flatMap (fun j => ts.map (rename (Prod.mk j) (Prod.mk j)))

theorem forest_blocks (r : ℕ) (t : Tree I L) :
    forestTokens (blockForest r t)=blocks r (tokens t) := by
  simp [forest_is_flat,blockForest,blocks,List.flatMap_map,tokens_relabel]

private def part : Token (Fin r×I) (Fin r×L) → Fin r
  | .enter p | .exit p | .leaf p => p.1

private theorem part_of (j : Fin r) (p : Token I L) : part (rename (Prod.mk j) (Prod.mk j) p)=j := by
  cases p <;> rfl

theorem block_nodup (r : ℕ) (ts : List (Token I L)) (nd : ts.Nodup) : (blocks r ts).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun j _ => nd.map (rename_injective (Prod.mk_right_injective j) (Prod.mk_right_injective j)),?_⟩
  apply (List.nodup_finRange r).imp
  intro i j ne p pi pj
  obtain ⟨t,_,e⟩ := List.mem_map.mp pi
  obtain ⟨s,_,f⟩ := List.mem_map.mp pj
  exact ne (((part_of i t).symm.trans (congrArg part (e.trans f.symm))).trans (part_of j s))

theorem block_all (r : ℕ) (ts : List (Token I L)) (has : ∀t,t∈ts) (p : Token (Fin r×I) (Fin r×L)) :
    p∈blocks r ts := by
  cases p with
  | enter q => exact List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨.enter q.2,has _,rfl⟩⟩
  | exit q => exact List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨.exit q.2,has _,rfl⟩⟩
  | leaf q => exact List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨.leaf q.2,has _,rfl⟩⟩

def perfect (k : ℕ) : (d : ℕ)→Tree (Nodes k d) (Tips k d)
  | 0 => .leaf ()
  | d+1 => .node none ((blockForest k (perfect k d)).map (relabel some id))

private theorem next (k d : ℕ) : tokens (perfect k (d+1))=
    Token.enter none :: ((blocks k (tokens (perfect k d))).map (rename some id) ++ [.exit none]) := by
  simp only [perfect,tokens,List.cons_append,List.cons.injEq,true_and]
  congr 1
  rw [←forest_blocks,forest_is_flat,forest_is_flat,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr; intro c _; exact tokens_relabel _ _ _

theorem traversal_nodup (k d : ℕ) : (tokens (perfect k d)).Nodup := by
  induction d with
  | zero => simp [perfect,tokens]
  | succ d ih =>
    rw [next,List.nodup_cons,List.nodup_append]
    have inj : Function.Injective (rename (some : Fin k×Nodes k d→_) (id : Tips k (d+1)→_)) :=
      rename_injective (Option.some_injective _) Function.injective_id
    have noEnter (p : Token (Fin k×Nodes k d) (Tips k (d+1))) : rename some id p ≠ .enter none := by cases p <;> simp [rename]
    have noExit (p : Token (Fin k×Nodes k d) (Tips k (d+1))) : rename some id p ≠ .exit none := by cases p <;> simp [rename]
    refine ⟨?_,(block_nodup _ _ ih).map inj,by simp,?_⟩
    · simp [noEnter]
    · intro p hp q hq eq
      obtain rfl := List.mem_singleton.mp hq
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
      exact noExit _ eq

theorem traversal_all (k d : ℕ) (t : Token (Nodes k d) (Tips k d)) : t∈tokens (perfect k d) := by
  induction d with
  | zero =>
    cases t with
    | enter v|exit v => exact v.elim
    | leaf u => cases u; simp [perfect,tokens]
  | succ d ih =>
    rw [next]
    have whole (q : Token (Fin k×Nodes k d) (Tips k (d+1))) :
        rename some id q∈(blocks k (tokens (perfect k d))).map (rename some id) :=
      List.mem_map.mpr ⟨q,block_all _ _ ih _,rfl⟩
    cases t with
    | enter p =>
      cases p with
      | none => simp
      | some q => exact List.mem_cons_of_mem _ (List.mem_append_left _ (whole (.enter q)))
    | exit p =>
      cases p with
      | none => simp
      | some q => exact List.mem_cons_of_mem _ (List.mem_append_left _ (whole (.exit q)))
    | leaf q => exact List.mem_cons_of_mem _ (List.mem_append_left _ (whole (.leaf q)))

#print axioms traversal_nodup
end WNPlane.Forest
