import WNSparsePalette
import Mathlib.Data.Fintype.BigOperators

/-! A finite grid has a point with a same-colour neighbour in every
coordinate line. One coding injection proves the sharp counting bound
without a division by the dimension or by the size of the palette. -/
namespace WellNestedWordProblem.PowerGrid
open WellNestedMCFG WNPlane.Contexts WellNestedWordProblem.SparsePalette

theorem coordinate_neighbors {I A C : Type} [Fintype I] [Fintype A] [Fintype C]
    (color : (I → A) → C) (room : Fintype.card I * Fintype.card C < Fintype.card A) :
    ∃ x : I→A, ∀ i, ∃ y : I→A, y≠x ∧ color y=color x ∧ ∀ j, j≠i → y j=x j := by
  classical
  by_contra! none
  choose bad witness using none
  let code (p : (I → A) × A) := (bad p.1,color p.1,Function.update p.1 (bad p.1) p.2)
  have inj : Function.Injective code := by
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    have i : bad x=bad y := congrArg Prod.fst eq
    have c : color x=color y := congrArg (fun p => p.2.1) eq
    have u : Function.update x (bad x) a=Function.update y (bad y) b := congrArg (fun p => p.2.2) eq
    rw [←i] at u
    have same : x=y := by
      by_contra ne
      obtain ⟨j,diff,other⟩ := witness x y (Ne.symm ne) c.symm
      have eqj := congrFun u j
      exact other (by simpa [Function.update_of_ne diff] using eqj.symm)
    subst y
    exact Prod.ext rfl (by simpa using congrFun u (bad x))
  have bound := Fintype.card_le_of_injective code inj
  have pos : 0<Fintype.card A := Nat.zero_lt_of_lt room
  have nonempty : Nonempty A := Fintype.card_pos_iff.mp pos
  have gridpos : 0<Fintype.card (I → A) := Fintype.card_pos
  simp only [Fintype.card_prod] at bound
  have strict := Nat.mul_lt_mul_of_pos_right room gridpos
  rw [Nat.mul_comm (Fintype.card (I→A)),←Nat.mul_assoc] at bound
  omega

/-- Points are arbitrary words in a *single fixed* ordered grammar.
The common nonzero displacement works for the central point and for
all its chosen neighbours, through every nonnegative multiple. -/
theorem grid_pumping {I A T N B : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype N]
    [LinearOrder T] [Finite T] (G : Grammar T N) (wn : G.WellNested)
    (k : Nat) (width : ∀ a, G.arity a≤k) (sort : ∀ w∈G.language, w.Pairwise (· ≤ ·))
    (f : T→List B) (m : T→Nat) (L : Nat) (word : (I→A)→List T)
    (der : ∀ x, word x ∈ G.language)
    (visible : ∀ x, ((word x).flatMap f).length ≤ L)
    (large : ∀ x, (base G m)^((colors (B:=B) G L).length+1)<MCFG.value m (word x))
    (room : Fintype.card I * (palette G f m).length < Fintype.card A) :
    ∃ (x : I→A) (e : T→Nat) (E : Finset T), E.card≤2*k ∧ (∀ t, 0<e t → t∈E) ∧
    let good (y : I→A) := ∃ h>0, ∀ n : Nat, ∃ v∈G.language, v.flatMap f=(word y).flatMap f ∧
      MCFG.value m v=MCFG.value m (word y)+n*h ∧ ∀ t, v.count t=(word y).count t+n*e t
    good x ∧ ∀ i, ∃ y : I→A, y≠x ∧ (∀ j, j≠i → y j=x j) ∧ good y := by
  classical
  let p := palette G f m
  choose color member sparse good using fun x => sparse_pumping G wn k width sort f m L (word x)
    (der x) (visible x) (large x)
  let label (x : I→A) : {e // e∈p.toFinset} := ⟨color x,List.mem_toFinset.mpr (member x)⟩
  have nr : Fintype.card I * Fintype.card {e // e∈p.toFinset} < Fintype.card A := by
    simpa only [Fintype.card_coe] using (Nat.mul_le_mul_left (Fintype.card I) (List.toFinset_card_le p)).trans_lt room
  obtain ⟨x,near⟩ := coordinate_neighbors label nr
  obtain ⟨E,size,cover⟩ := sparse x
  refine ⟨x,color x,E,size,cover,good x,fun i => ?_⟩
  obtain ⟨y,ne,same,where_⟩ := near i
  have sameVec : color y=color x := congrArg Subtype.val same
  exact ⟨y,ne,where_,sameVec ▸ good y⟩

#print axioms grid_pumping
end WellNestedWordProblem.PowerGrid
