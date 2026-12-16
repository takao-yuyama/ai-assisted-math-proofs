import WNPlaneForest
import WNPlaneActiveNode

/-! The active-node argument iterated over an actual finite forest. A
nonzero increment on a leaf forces every leaf below its root to move. -/
namespace WNPlane.Forest
open GridConjugation ActiveDirections ActiveNode ShortCoset Transversal
open WellNestedMCFG
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (E InfiniteOrder Related)
attribute [local instance] WNPlane.projectInstance
variable {I L G T : Type} [Group G]

private theorem tree_induct {P : Tree I L→Prop} (leaf : ∀j,P (.leaf j))
    (node : ∀i cs,(∀d∈cs,P d)→P (.node i cs)) (t : Tree I L) : P t := by
  refine Tree.rec (motive_1:=P) (motive_2:=fun cs => ∀d∈cs,P d) leaf node (by simp) ?_ t
  intro d ds hd hs x hx
  exact (List.mem_cons.mp hx).elim (fun e => e ▸ hd) (hs _)

private theorem invariant_pow (g : G) (n : ℕ) : E g (g^n) :=
  (commensuratorSubgroup g).pow_mem (MullerSchupp.ParentCosets.e_refl g) n

private theorem pow_conj (g : G) (s n : ℕ) : MullerSchupp.ParentCosets.conj (g^s) (g^n)=g^n := by
  change g^s*g^n*(g^s)⁻¹=g^n
  rw [((Commute.refl g).pow_pow s n).eq,mul_inv_cancel_right]

theorem anchored_in (a : I→G) (b : L→G) (u : I→ℕ) (n : ℕ) (present : Tree I L→Prop)
    (down : ∀{i cs c},present (.node i cs) → c∈cs → present c)
    (rules : ∀i cs, present (.node i cs) →
      (cs.map (fun c => (root a b c)^n)).prod=(a i)^n)
    (c : Tree I L) (sub : present c) :
    value a b u (fun _ => n) (tokens c)=(root a b c)^n := by
  revert sub
  induction c using tree_induct with
  | leaf j => intro _; exact mul_one _
  | node i cs ih =>
    intro sub
    rw [value_node,value_children]
    have childval (t : Tree I L) (ht : t∈cs) := ih t ht (down sub ht)
    rw [List.map_congr_left childval,rules i cs sub]
    exact pow_conj _ _ _

theorem anchored (a : I→G) (b : L→G) (u : I→ℕ) (n : ℕ) (whole : List (Token I L))
    (rules : ∀i cs, Contains (tokens (.node i cs)) whole →
      (cs.map (fun c => (root a b c)^n)).prod=(a i)^n)
    (c : Tree I L) (sub : Contains (tokens c) whole) :
    value a b u (fun _ => n) (tokens c)=(root a b c)^n :=
  anchored_in a b u n (fun c => Contains (tokens c) whole) (fun h hd => (child _ hd).trans h) rules c sub

theorem constant_of_dead (a : I→G) (b : L→G) (u : I→ℕ) (N : ℕ) (e : L→ℕ) (c : Tree I L)
    (dead : ∀j∈leaves c,e j=0) (t : ℕ) :
    polynomial (word a b u N e c) t=value a b u (fun _ => N) (tokens c) := by
  rw [eval_word]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  cases p with
  | enter|exit => rfl
  | leaf j =>
    have hj : j∈leaves c := List.mem_filterMap.mpr ⟨.leaf j,hp,rfl⟩
    simp [term,dead j hj]

theorem descent_in {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (lines : MullerSchupp.ParentCosets.LocalLines G)
    {M : ℕ} (no : NoShortIdentity G M) (a : I→G) (b : L→G)
    (infA : ∀i,InfiniteOrder (a i)) (infB : ∀j,InfiniteOrder (b j))
    (growth : ∀g:G,InfiniteOrder g→RelativePolynomial S (commensuratorSubgroup g))
    (u : I→ℕ) (N : ℕ) (e : L→ℕ) (present : Tree I L→Prop)
    (down : ∀{i cs c},present (.node i cs) → c∈cs → present c)
    (rules : ∀i cs,present (.node i cs) →
      (cs.map (fun c => (root a b c)^N)).prod=(a i)^N)
    (gate : ∀i cs,present (.node i cs) → ∀t:ℕ,
      E (a i) (value a b u (fun j => N+t*e j) (tokens (.node i cs))))
    (base : ∀i cs,present (.node i cs) →
      cs.length<M ∧ (full (fun c => (root a b c)^N) (root a b) 1 cs).Pairwise (fun x y => ¬Related x y) ∧
      ∀v∈full (fun c => (root a b c)^N) (root a b) 1 cs,¬Related (a i) v)
    (c : Tree I L) (sub : present c) (on : ∃j∈leaves c,0<e j) :
    (∀j∈leaves c,0<e j) ∧ Persistent (polynomial (word a b u N e c)) := by
  classical
  revert sub on
  induction c using tree_induct with
  | leaf j =>
    intro _ on
    have one : leaves (.leaf (I:=I) j)=[j] := rfl
    rw [one] at on ⊢
    have pos : 0<e j := by simpa using on
    refine ⟨by simpa using pos,?_⟩
    intro t h hp constant
    have at_ (s:ℕ) : polynomial (word a b u N e (.leaf j)) s=(b j)^(N+s*e j) := by rw [eval_word]; exact mul_one _
    have eq := constant 1
    rw [at_,at_,Nat.one_mul] at eq
    have inj : Function.Injective (fun q:ℕ => (b j)^q) := by
      intro x y he
      apply WellNestedWordProblem.CyclicUndistorted.pow_injective (infB j)
      simpa only [natPow_project] using he
    have bad := inj eq
    rw [Nat.add_mul] at bad
    have increment := Nat.mul_pos hp pos
    omega
  | node i cs recurse =>
    intro sub on
    let act (d : Tree I L) := decide (∃j∈leaves d,0<e j)
    have selected (d) : act d=true ↔ ∃j∈leaves d,0<e j := by simp [act]
    have hit : ∃d∈cs,act d=true := by
      obtain ⟨j,hj,pos⟩ := on
      rw [leaves_node] at hj
      obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp hj
      exact ⟨d,hd,(selected _).mpr ⟨j,mem,pos⟩⟩
    have ih (d : Tree I L) (hd : d∈cs) (active : act d=true) :=
      recurse d hd (down sub hd) ((selected _).mp active)
    have rootinf (d : Tree I L) : InfiniteOrder (root a b d) := by cases d with | leaf j => exact infB _ | node k _ => exact infA _
    have childgate (d : Tree I L) (hd : d∈cs) (n : ℕ) : E (root a b d) (polynomial (word a b u N e d) n) := by
      rw [eval_word]
      cases d with
      | leaf j =>
        change E (b j) (b j^(N+n*e j)*1)
        rw [mul_one]; exact invariant_pow _ _
      | node p ds => exact gate p ds (down sub hd) n
    have dead (d : Tree I L) (hd : d∈cs) (off : act d=false) (t : ℕ) :
        polynomial (word a b u N e d) t=root a b d^N := by
      have none (j) (hj : j∈leaves d) : e j=0 := by
        by_contra! ne
        have := (selected d).mpr ⟨j,hj,Nat.pos_of_ne_zero ne⟩
        simp [off] at this
      rw [constant_of_dead a b u N e d none t]
      exact anchored_in a b u N present down rules d (down sub hd)
    have agrees (n : ℕ) : node (a i^u i) cs (fun d => polynomial (word a b u N e d)) n =
        polynomial (word a b u N e (.node i cs)) n := by
      rw [eval_word,value_node,value_children]
      unfold node
      change _ = _ * _ * _
      congr 2
      apply congrArg List.prod
      apply List.map_congr_left
      intro d _; exact eval_word _ _ _ _ _ _ _
    obtain ⟨len,dist,away⟩ := base i cs sub
    obtain ⟨all,varies⟩ := active_node m wp fin gen lines no cs len (a i) (a i^u i) (infA i) (invariant_pow _ _)
      (root a b) (fun d => root a b d^N) (fun d _ => rootinf d) (fun _ _ => invariant_pow _ _) dist away
      (word a b u N e) childgate (fun n => by rw [agrees,eval_word]; exact gate i cs sub n)
      (growth _ (infA _)) (fun d _ => growth _ (rootinf d)) act hit (fun d hd yes => (ih d hd yes).2) dead
    refine ⟨?_,?_⟩
    · intro j hj
      rw [leaves_node] at hj
      obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp hj
      exact (ih _ hd (all _ hd)).1 _ mem
    · simpa only [Persistent,agrees] using varies

theorem descent {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (lines : MullerSchupp.ParentCosets.LocalLines G)
    {M : ℕ} (no : NoShortIdentity G M) (a : I→G) (b : L→G)
    (infA : ∀i,InfiniteOrder (a i)) (infB : ∀j,InfiniteOrder (b j))
    (growth : ∀g:G,InfiniteOrder g→RelativePolynomial S (commensuratorSubgroup g))
    (u : I→ℕ) (N : ℕ) (e : L→ℕ) (whole : List (Token I L))
    (rules : ∀i cs,Contains (tokens (.node i cs)) whole →
      (cs.map (fun c => (root a b c)^N)).prod=(a i)^N)
    (gate : ∀i cs,Contains (tokens (.node i cs)) whole → ∀t:ℕ,
      E (a i) (value a b u (fun j => N+t*e j) (tokens (.node i cs))))
    (base : ∀i cs,Contains (tokens (.node i cs)) whole →
      cs.length<M ∧ (full (fun c => (root a b c)^N) (root a b) 1 cs).Pairwise (fun x y => ¬Related x y) ∧
      ∀v∈full (fun c => (root a b c)^N) (root a b) 1 cs,¬Related (a i) v)
    (c : Tree I L) (sub : Contains (tokens c) whole) (on : ∃j∈leaves c,0<e j) :
    (∀j∈leaves c,0<e j) ∧ Persistent (polynomial (word a b u N e c)) :=
  descent_in m wp fin gen lines no a b infA infB growth u N e (fun c => Contains (tokens c) whole)
    (fun h hd => (child _ hd).trans h) rules gate base c sub on

#print axioms descent
end WNPlane.Forest
