import WNFixedWidth
import WNPowerGrid

/-! Finite grids of group equations produce one shared, nonzero sparse
period. The fan-out bound is uniform in the equation and its number of
variables; the palette size is fixed before the grid side is chosen. -/
namespace WellNestedWordProblem.GroupPowerGrid
open WellNestedMCFG WellNestedWordProblem.BoundedSlices WellNestedWordProblem.SparsePalette WNPlane.Contexts
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.GroupComparisons (GroupLaw)

def mask {A : Type} [DecidableEq A] (V : Finset A) (i : A) : List A := if i∈V then [i] else []

private theorem visible_count {A : Type} [DecidableEq A] (V : Finset A) (w : List A)
    {t : A} (visible : t∈V) : (w.flatMap (mask V)).count t=w.count t := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a∈V
    · simp [mask,h,ih,List.count_cons]
    · have ne : a≠t := fun eq => h (eq ▸ visible)
      simp [mask,h,ne,ih]

private theorem block_count (x : Fin n → Nat) (i : Fin n) : (blocks x).count i=x i := by
  rw [←counts,counts_blocks]

private theorem lift_solutions {X : Type} [GroupLaw X] {a : Fin n→X}
    (H : Grammar (Fin n) N) (lang : H.language = {w | read a w=GroupLaw.one ∧ w.Pairwise (·≤·)})
    (V : Finset (Fin n)) (x e : Fin n→Nat)
    (h : ∃ h>0, ∀ t : Nat, ∃ w∈H.language, w.flatMap (mask V)=(blocks x).flatMap (mask V) ∧
      MCFG.value (fun _ => (1:Nat)) w = MCFG.value (fun _ => 1) (blocks x)+t*h ∧
      ∀ i, w.count i=(blocks x).count i+t*e i) :
    e≠0 ∧ (∀ i∈V,e i=0) ∧ ∀ t, read a (blocks (fun i => x i+t*e i))=GroupLaw.one := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨v,hv,vis,len,num⟩ := h 1
  refine ⟨fun zero => ?_,fun i hi => ?_,fun t => ?_⟩
  · have counts (i : Fin n) : v.count i=(blocks x).count i := by simpa [zero] using num i
    have same := (List.perm_iff_count.mpr counts).length_eq
    simp only [value_one,Nat.one_mul] at len
    omega
  · have eq := congrArg (List.count i) vis
    rw [visible_count V v hi,visible_count V _ hi,num,Nat.one_mul] at eq
    omega
  · obtain ⟨v,hv,_,_,num⟩ := h t
    rw [lang] at hv
    have c : MCFG.value unitVector v=fun i => x i+t*e i := by funext i; rw [counts,num,block_count]
    rw [←c,blocks_counts hv.2]
    exact hv.1

theorem uniform_group_grid {X T : Type} [GroupLaw X] {ev : T→X} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) :
    ∃ k, ∀ n (a : Fin n→X) (V : Finset (Fin n)), ∃ colors : Nat, ∀ r M : Nat, r*colors<M →
      ∀ L : Nat, ∃ cutoff : Nat, ∀ x : (Fin r→Fin M)→Fin n→Nat,
      (∀ u, read a (blocks (x u))=GroupLaw.one) →
      (∀ u, ((blocks (x u)).flatMap (mask V)).length≤L) →
      (∀ u, cutoff<(blocks (x u)).length) →
      ∃ (u : Fin r→Fin M) (e : Fin n→Nat) (E : Finset (Fin n)), E.card≤2*k ∧ (∀ i, 0<e i → i∈E) ∧ e≠0 ∧
        (∀ i∈V,e i=0) ∧
        let pump (z : Fin r→Fin M) := ∀ t : Nat, read a (blocks (fun i => x z i+t*e i))=GroupLaw.one
        pump u ∧ ∀ i, ∃ v : Fin r→Fin M, v≠u ∧ (∀ j, j≠i → v j=u j) ∧ pump v := by
  classical
  obtain ⟨k,all⟩ := WellNestedWordProblem.FixedWidth.uniform_ordered_slices m wp
  refine ⟨k,fun n a V => ?_⟩
  obtain ⟨N,ft,H,wn,width,lang⟩ := all n a
  let _ : Fintype N := ft
  let f := mask V
  let mark := fun _ : Fin n => (1:Nat)
  refine ⟨(palette H f mark).length,fun r M room L =>
    ⟨(base H mark)^((WNPlane.Contexts.colors (B:=Fin n) H L).length+1),fun x eq vis len => ?_⟩⟩
  let words (u : Fin r→Fin M) := blocks (x u)
  have sorted (w) (hw : w∈H.language) : w.Pairwise (· ≤ ·) := by rw [lang] at hw; exact hw.2
  have valid (u) : words u∈H.language := by rw [lang]; exact ⟨eq u,sorted_blocks _⟩
  obtain ⟨u,e,E,cap,covers,good,near⟩ := WellNestedWordProblem.PowerGrid.grid_pumping H wn k width sorted f mark L words
    valid vis (fun v => by simpa [words,mark,value_one] using len v) (by simpa using room)
  obtain ⟨nonzero,hidden,ray⟩ := lift_solutions H lang V (x u) e good
  refine ⟨u,e,E,cap,covers,nonzero,hidden,ray,fun i => ?_⟩
  obtain ⟨v,ne,along,hv⟩ := near i
  exact ⟨v,ne,along,(lift_solutions H lang V (x v) e hv).2.2⟩

#print axioms uniform_group_grid
end WellNestedWordProblem.GroupPowerGrid
