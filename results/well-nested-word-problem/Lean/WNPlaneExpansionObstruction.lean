import WNPlaneExpansionDirections
import WNPlaneExpansionLabels
import WNPlaneCyclicRows

/-! A finite stationary expansion system of branching at least two
produces arbitrarily many leaves under every root. -/
namespace WNPlane.Forest
open ShortCoset ActiveDirections WellNestedMCFG
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T Z : Type} [Group G]

theorem substitution_obstruction {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    {S : Set G} (fin : S.Finite) (gen : Subgroup.closure S=⊤) (lines : MullerSchupp.ParentCosets.LocalLines G)
    (growth : ∀g:G,InfiniteOrder g→RelativePolynomial S (commensuratorSubgroup g))
    [Fintype Z] (f : Z→G) (inf : ∀z,InfiniteOrder (f z))
    {r k M : ℕ} (pos : 0<r) (branch : 2≤k) (short : k<M) (no : NoShortIdentity G M)
    (roots : Fin r→Z) (unit : ∀n:ℕ,((List.finRange r).map (fun i => (f (roots i))^n)).prod=1)
    (step : Z→Fin k→Z)
    (rules : ∀z,let w := (List.finRange k).map (fun j => f (step z j))
      (∀n:ℕ,pure w n=(f z)^n) ∧ ∃B:ℕ,∀n>B,(prefixDirections w n).Pairwise (fun x y => ¬Related x y) ∧
        ∀v∈prefixDirections w n,¬Related (f z) v) : False := by
  classical
  obtain ⟨K,H⟩ := actual_obstruction m wp fin gen lines growth
  let d := 2*K
  have deep : ∀h:ℕ,h<k^h := by
    intro h
    induction h with
    | zero => simp
    | succ h ih =>
      rw [pow_succ]
      have stepSize := Nat.mul_le_mul_left (k^h) branch
      omega
  let I := Fin r × Nodes k d
  let L := Fin r × Tips k d
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype L := Fintype.ofFinite L
  let a : I→G := fun (i,s) => f (nodeState step (roots i) d s)
  let b : L→G := fun (i,s) => f (leafState step (roots i) d s)
  let cs := blockForest r (perfect k d)
  let tip : L := (⟨0,pos⟩,sampleTip (⟨0,by omega⟩:Fin k) d)
  choose bound good using fun z => (rules z).2
  let B := Finset.univ.sup bound
  let Q (z : G) (w : List G) := w.length=k ∧ (∀n:ℕ,pure w n=z^n) ∧ ∀n>B,
    (prefixDirections w n).Pairwise (fun x y => ¬Related x y) ∧ ∀v∈prefixDirections w n,¬Related z v
  have row (z : Z) : Q (f z) ((List.finRange k).map (fun j => f (step z j))) :=
    ⟨by simp,(rules z).1,fun n big => good z n (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ z)) big)⟩
  have rootGood (c) (hc : c∈cs) : Valid a b Q c := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    apply valid_relabel
    exact valid_perfect step f Q row (roots i) d
  have atNode (i cs') (hs : Occurs cs (.node i cs')) : Q (a i) (cs'.map (root a b)) := by
    cases Valid.at_occurrence rootGood hs with | node rule _ => exact rule
  have rootEq (i : Fin r) : root a b (relabel (Prod.mk i) (Prod.mk i) (perfect k d))=f (roots i) := by
    rw [root_relabel]; exact root_perfect step (roots i) f d
  apply H I L tip a b cs M B no (fun i => inf _) (fun j => inf _) (by rw [forest_blocks]; exact block_nodup _ _ (traversal_nodup _ _))
    (by rw [forest_blocks]; exact block_all _ _ (traversal_all _ _))
  · intro n; simpa only [cs,blockForest,List.map_map,Function.comp_def,rootEq] using unit n
  · intro i cs' hs n
    have h := (atNode i cs' hs).2.1 n
    simpa only [pure_product,List.map_map,Function.comp_def] using h
  · intro N above i cs' hs
    have h := atNode i cs' hs
    rw [full_prefix]
    exact ⟨(by simpa using h.1) ▸ short,(h.2.2 N above).1,(h.2.2 N above).2⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact (deep d).trans_le (many_leaves r k d i)

#print axioms substitution_obstruction
end WNPlane.Forest
