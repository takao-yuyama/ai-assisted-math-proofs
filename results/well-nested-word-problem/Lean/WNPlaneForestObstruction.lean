import WNPlaneForestIndices
import WNPlaneForestDescent

/-! A forest of expanded shorter identities with more than twice the
grammar width under each root contradicts the sparse period bound. -/
namespace WNPlane.Forest
open GridConjugation ShortCoset ActiveDirections WellNestedMCFG
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {I L G T : Type} [Group G]

private theorem sub_nodup {s w : List (Token I L)} (sub : Contains s w) (nd : w.Nodup) : s.Nodup := by
  obtain ⟨p,q,rfl⟩ := sub
  exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1

private theorem leaf_mem (j : L) (c : Tree I L) : j∈leaves c ↔ Token.leaf j∈tokens c := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp h
    cases x with
    | enter | exit => contradiction
    | leaf l => cases e; exact hx
  · intro h; exact List.mem_filterMap.mpr ⟨.leaf j,h,rfl⟩

private theorem nodup_leaves (c : Tree I L) (nd : (tokens c).Nodup) : (leaves c).Nodup := by
  let keep : Token I L→Option L := fun | .leaf j => some j | _ => none
  have f (w : List (Token I L)) (h : w.Nodup) : (w.filterMap keep).Nodup := by
    induction w with
    | nil => simp
    | cons t w ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
      cases t with
      | enter i|exit i => exact ih tail
      | leaf j =>
        apply List.nodup_cons.mpr
        refine ⟨?_,ih tail⟩
        intro mem
        obtain ⟨t,ht,e⟩ := List.mem_filterMap.mp mem
        cases t with | enter | exit => contradiction | leaf k => cases e; exact fresh ht
  exact f _ nd

inductive Occurs (forest : List (Tree I L)) : Tree I L→Prop where
  | root {t} (member : t∈forest) : Occurs forest t
  | child {i cs t} (parent : Occurs forest (.node i cs)) (member : t∈cs) : Occurs forest t

theorem Occurs.contains {forest : List (Tree I L)} {t : Tree I L} (occ : Occurs forest t) :
    Contains (tokens t) (forestTokens forest) := by
  induction occ with
  | root h => exact listed h
  | child _ h ih => exact (Forest.child _ h).trans ih

theorem actual_obstruction {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (lines : MullerSchupp.ParentCosets.LocalLines G)
    (growth : ∀g:G,InfiniteOrder g→RelativePolynomial S (commensuratorSubgroup g)) :
    ∃K : ℕ,∀ (I L : Type) [Fintype I] [Fintype L] (_leaf:L)
      (a : I→G) (b : L→G) (forest : List (Tree I L)) (M B : ℕ),
      NoShortIdentity G M → (∀i,InfiniteOrder (a i)) → (∀j,InfiniteOrder (b j)) →
      (forestTokens forest).Nodup → (∀tag,tag∈forestTokens forest) →
      (∀n:ℕ,(forest.map (fun c => root a b c^n)).prod=1) →
      (∀i cs,Occurs forest (.node i cs) →
        ∀n:ℕ,(cs.map (fun c => root a b c^n)).prod=a i^n) →
      (∀N>B,∀i cs,Occurs forest (.node i cs) →
        cs.length<M ∧ (full (fun c => (root a b c)^N) (root a b) 1 cs).Pairwise (fun x y => ¬Related x y) ∧
        ∀v∈full (fun c => (root a b c)^N) (root a b) 1 cs,¬Related (a i) v) →
      ¬∀c∈forest,2*K<(leaves c).length := by
  classical
  obtain ⟨K,all⟩ := sparse_traversal m wp
  refine ⟨K,?_⟩
  intro I L _ _ leaf a b forest M B no infA infB nd total rootUnit rules base depth
  let whole := forestTokens forest
  have valid (u : I→ℕ) (n : ℕ) : GridConjugation.value a b u (fun _ => n) whole=1 := by
    rw [value_children,List.map_congr_left (fun c hc => anchored_in a b u n (Occurs forest) (fun h d => Occurs.child h d) (fun i cs h => rules i cs h n) c (.root hc))]
    exact rootUnit n
  obtain ⟨N,large,u,e,nz,sparse,unit,change⟩ := all I L leaf a b whole nd total valid B
  have gate (i : I) (cs : List (Tree I L)) (sub : Contains (tokens (.node i cs)) whole) (t : ℕ) :=
    grid_gates a b whole nd u (fun j => N+t*e j) (unit t)
      (fun i => by obtain ⟨v,xi,rest,pump⟩ := change i; exact ⟨v,xi,rest,pump t⟩) i cs sub
  obtain ⟨j,hj⟩ := nz
  have occurs := total (.leaf j)
  rw [forest_is_flat] at occurs
  obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp occurs
  have sub := listed hc
  have result := descent_in m wp fin gen lines no a b infA infB growth u N e (Occurs forest) (fun h d => Occurs.child h d)
    (fun i cs hs => rules i cs hs N) (fun i cs h => gate i cs h.contains) (base N large) c (.root hc) ⟨j,(leaf_mem j c).mpr mem,hj⟩
  have small : (leaves c).toFinset ⊆ Finset.univ.filter (fun j => 0<e j) :=
    fun j h => Finset.mem_filter.mpr ⟨Finset.mem_univ j,result.1 j (List.mem_toFinset.mp h)⟩
  have cap := (Finset.card_le_card small).trans sparse
  rw [List.toFinset_card_of_nodup (nodup_leaves c (sub_nodup sub nd))] at cap
  exact (Nat.not_lt_of_ge cap) (depth c hc)

theorem obstruction {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (lines : MullerSchupp.ParentCosets.LocalLines G)
    (growth : ∀g:G,InfiniteOrder g→RelativePolynomial S (commensuratorSubgroup g)) :
    ∃K : ℕ,∀ (I L : Type) [Fintype I] [Fintype L] (_leaf:L)
      (a : I→G) (b : L→G) (forest : List (Tree I L)) (M B : ℕ),
      NoShortIdentity G M → (∀i,InfiniteOrder (a i)) → (∀j,InfiniteOrder (b j)) →
      (forestTokens forest).Nodup → (∀tag,tag∈forestTokens forest) →
      (∀n:ℕ,(forest.map (fun c => root a b c^n)).prod=1) →
      (∀i cs,Contains (tokens (.node i cs)) (forestTokens forest) →
        ∀n:ℕ,(cs.map (fun c => root a b c^n)).prod=a i^n) →
      (∀N>B,∀i cs,Contains (tokens (.node i cs)) (forestTokens forest) →
        cs.length<M ∧ (full (fun c => (root a b c)^N) (root a b) 1 cs).Pairwise (fun x y => ¬Related x y) ∧
        ∀v∈full (fun c => (root a b c)^N) (root a b) 1 cs,¬Related (a i) v) →
      ¬∀c∈forest,2*K<(leaves c).length := by
  obtain ⟨K,H⟩ := actual_obstruction m wp fin gen lines growth
  refine ⟨K,?_⟩
  intro I L inst₁ inst₂ leaf a b forest M B no ia ib nd total unit rules base
  exact H I L leaf a b forest M B no ia ib nd total unit (fun i cs h => rules i cs h.contains)
    (fun N big i cs h => base N big i cs h.contains)

#print axioms obstruction
end WNPlane.Forest
