import WNMarkedExchange
import MarkedShorteningTree
import AmenableBlockClusters

/-! Mark the literal positions in an accepted word. Every node of the same
bounded-branching tree retains its original grammatical occurrence and an
outside context accepting every replacement with the same nonterminal name.
Cutting this tree counts each physical mark exactly once. -/
namespace WellNestedWordProblem.MarkedDerivation
open WellNestedWordProblem.WellNestedInsertion
open WellNestedWordProblem.ThreeTree (nsum nsum_le nsum_const)
open WellNestedWordProblem.ThreeTree.Grammar
open WellNestedWordProblem.MarkedShorteningTree
variable {T N : Type}

structure Occurrence (rs : List (Rule N T)) (start : N) (w : List T) where
  slot : Slot N T
  tuple : Tuple T
  outside : Context T
  derived : Raw rs slot tuple
  reconstruct : plug outside tuple = w
  replace : Admits rs start outside slot
  unique : (holes outside).Nodup
  bounded : ∀ j ∈ holes outside, j < rankCap rs

private theorem marked_tree {rs : List (Rule N T)} {start : N}
    (lin : ∀ r ∈ rs, r.Linear) (f : T → Nat) (bits : ∀ t, f t ≤ 1)
    {s : Slot N T} {xs : Tuple T} (der : Raw rs s xs) (c : Context T)
    (uniq : (holes c).Nodup) (bd : ∀ j ∈ holes c, j < rankCap rs)
    (adm : Admits rs start c s) :
    ∃ t : Tree Unit (rankCap rs) (branchCap rs),
      mass t = markWeight f c xs ∧
      ∀ u, Below u t → ∃ o : Occurrence rs start (plug c xs),
        markWeight f o.outside o.tuple = mass u := by
  induction der generalizing c with
  | literal a =>
    let z := markWeight f c (single [a])
    have le : z ≤ rankCap rs := by
      have step := nsum_le (holes c) (f := fun j => nsum (single [a] j) f) (g := fun _ => 1)
        (by intro j _; cases j with
            | zero => simpa [single,nsum] using bits a
            | succ j => simp [single,nsum])
      rw [nsum_const,Nat.mul_one] at step
      exact step.trans (hole_bound c uniq bd)
    let t : Tree Unit (rankCap rs) (branchCap rs) :=
      .node () ⟨z,by omega⟩ 0 (Nat.zero_le _) Fin.elim0
    have root : mass t = z := by simp [t,mass]
    refine ⟨t,root,?_⟩
    intro u below
    dsimp only [t] at below
    cases below with
    | refl => exact ⟨⟨_,_,c,.literal a,rfl,adm,uniq,bd⟩,root.symm⟩
    | under i _ => exact i.elim0
  | prod p hp vals kids ih =>
    let childCtx (j : Fin p.n) := focus p vals j c
    have chooseTree (j : Fin p.n) := ih j (childCtx j) (focus_linear _ (lin p hp) _ _ _ uniq)
      (focus_bound _ (finite_rank hp) _ _ _) (focus_admits _ hp _ kids _ adm)
    choose ts sizes occ using chooseTree
    let t : Tree Unit (rankCap rs) (branchCap rs) :=
      .node () 0 p.n (finite_branch hp) ts
    have root : mass t = markWeight f c (p.eval vals) := by
      change 0 + ((List.finRange p.n).map (fun i => mass (ts i))).sum = _
      simp only [Nat.zero_add]
      calc _ = nsum (List.finRange p.n) (fun i => markWeight f (childCtx i) (vals i)) :=
              congrArg List.sum (List.map_congr_left fun i _ => sizes i)
           _ = _ := child_weights p vals f c
    refine ⟨t,root,?_⟩
    intro u below
    dsimp only [t] at below
    cases below with
    | refl => exact ⟨⟨_,_,c,.prod p hp vals kids,rfl,adm,uniq,bd⟩,root.symm⟩
    | under i inside =>
      rw [←focus_preserves p vals i c]
      exact occ i u inside

theorem accepted_tree {rs : List (Rule N T)} {start : N}
    (lin : ∀ r ∈ rs, r.Linear) (f : T → Nat) (bits : ∀ t, f t ≤ 1)
    {w : List T} (der : RawLanguage rs start w) :
    ∃ t : Tree Unit (rankCap rs) (branchCap rs),
      mass t = nsum w f ∧ ∀ u, Below u t → ∃ o : Occurrence rs start w,
      markWeight f o.outside o.tuple = mass u := by
  obtain ⟨xs,der,rfl⟩ := der
  let c : Context T := [.inr 0]
  have adm : Admits rs start c (.name start) := by
    intro ys h; exact ⟨ys,h,by simp [c,plug]⟩
  have bd : ∀ j ∈ holes c, j < rankCap rs := by simp [c,holes,rankCap]
  have h := marked_tree lin f bits der c (by simp [c,holes]) bd adm
  have res : plug c xs = xs 0 := by simp [c,plug]
  have marks : markWeight f c xs = nsum (xs 0) f := by simp [c,markWeight,holes,nsum]
  rw [res,marks] at h
  exact h

/-- The recursive counter runs on the actual finite arities, without dummy
children. Its good nodes are exactly the cuts with at most two open holes. -/
def clusters {a b : Nat} (m : Nat) : Tree Unit a b → WellNestedWordProblem.AmenableBlockClusters.Counts
  | .node _ z n _ child => WellNestedWordProblem.AmenableBlockClusters.process m z.val
      ((List.finRange n).map (fun i => clusters m (child i)))

private theorem child_totals (xs : List WellNestedWordProblem.AmenableBlockClusters.Counts) :
    (WellNestedWordProblem.AmenableBlockClusters.children xs).total = (xs.map WellNestedWordProblem.AmenableBlockClusters.Counts.total).sum := by
  induction xs with
  | nil => rfl
  | cons q qs ih => simp [WellNestedWordProblem.AmenableBlockClusters.children,WellNestedWordProblem.AmenableBlockClusters.join,ih]

theorem cluster_invariants {a b : Nat} (m : Nat) (positive : 0 < m) (t : Tree Unit a b) :
    let r := clusters m t
    r.valid (b*(m-1)+a) ∧ r.pending < m ∧ r.total = mass t := by
  induction t with
  | node name z n bound ch ih =>
    let xs := (List.finRange n).map (fun i => clusters m (ch i))
    obtain ⟨v,small,total⟩ := WellNestedWordProblem.AmenableBlockClusters.node_certified positive (Nat.le_of_lt_succ z.isLt)
      xs (show xs.length ≤ b by simpa [xs] using bound) (by
        intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact ⟨(ih i).1,(ih i).2.1⟩)
    refine ⟨v,small,?_⟩
    rw [show clusters m (.node name z n bound ch) = WellNestedWordProblem.AmenableBlockClusters.process m z.val xs from rfl]
    rw [total,child_totals]
    simp [mass,xs,List.map_map,Function.comp_def,fun i => (ih i).2.2,Nat.add_comm]

/-- Uniform grammatical tree and cluster bounds, for arbitrarily placed marks
at the positions of an actual word, allowing unmarked or even empty words. -/
theorem of_wellNested [Finite T] [Nonempty T] {L : WellNestedMCFG.Language T}
    (wn : WellNestedMCFG.IsWellNestedMCFL L) :
    ∃ (N : Type) (rs : List (Rule N (T × Bool))) (s : N),
      (∀ w, RawLanguage rs s w ↔ w.map Prod.fst ∈ L) ∧
      ∀ w : List (T × Bool), w.map Prod.fst ∈ L →
      let f := fun x : T × Bool => if x.2 then 1 else 0
      ∃ t : Tree Unit (rankCap rs) (branchCap rs),
        mass t = nsum w f ∧
        (∀ u, Below u t → ∃ o : Occurrence rs s w, markWeight f o.outside o.tuple = mass u) ∧
        ∀ m, 0 < m → let r := clusters m t
          r.total = nsum w f ∧ r.pending < m ∧ 2 * (r.good + r.bad) ≤ 3 * r.good ∧
          nsum w f ≤ (m-1) + (branchCap rs*(m-1)+rankCap rs)*(r.good+r.bad) := by
  classical
  let t : T × Bool := (Classical.choice ‹Nonempty T›,false)
  have marked := WNPlane.inverse_letters wn (Prod.fst : T × Bool → T)
    (fun x => (x,false)) (fun _ => rfl)
  obtain ⟨V,_,tab,s,_,linear,lang⟩ := WellNestedWordProblem.StandardGrammar.standard_of_wellNested marked
  let rs := tab.map (WellNestedWordProblem.ThreeTree.Standard.Production.compile · t)
  have safe (π) (hp : π ∈ rs) : π.Linear := by
    obtain ⟨p,hOrig,rfl⟩ := List.mem_map.mp hp
    exact p.compile_linear _ (linear p hOrig)
  have equiv (w) : RawLanguage rs s w ↔ w.map Prod.fst ∈ L :=
    (WellNestedWordProblem.ThreeTree.Standard.compile_language tab t s w).trans (lang w)
  refine ⟨V,rs,s,equiv,?_⟩
  intro w accepted f
  obtain ⟨tree,total,located⟩ := accepted_tree safe f (by intro x; simp [f]; split <;> decide)
    ((equiv _).mpr accepted)
  refine ⟨tree,total,located,fun m hm => ?_⟩
  obtain ⟨v,hp,sz⟩ := cluster_invariants m hm tree
  have many := WellNestedWordProblem.AmenableBlockClusters.many_good v hp
  exact ⟨sz.trans total,hp,many.1,by rw [←total,←sz]; exact many.2⟩

#print axioms of_wellNested

end WellNestedWordProblem.MarkedDerivation
