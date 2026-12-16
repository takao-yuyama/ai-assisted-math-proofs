import WNExchangeTorsionCover

/-! Counting independently and uniformly sampled finite sets in a torsion
subgroup, with a uniform bound on solutions of positive equations. -/
namespace WellNestedWordProblem.Exchange.TorsionCount
open WellNestedWordProblem.Exchange.Period WellNestedWordProblem.Exchange.TorsionRecord WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Word
open WellNestedWordProblem.Exchange.TorsionEquation WellNestedWordProblem.Exchange.TorsionCover WellNestedWordProblem.ThreeTree.Grammar
open scoped BigOperators Classical
variable {X I J T G : Type} [Group G]

noncomputable def hits (p : Prop) : Nat := if p then 1 else 0

private def swapAt [DecidableEq I] (i : I) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by
    ext j <;> simp [Function.update_idem]
  right_inv p := by
    ext j <;> simp [Function.update_idem]

/-- Replace one coordinate by a fresh independent sample and keep the
forgotten coordinate. The reassignment is an involution on pairs. -/
theorem count_update [Fintype I] [DecidableEq I] [Fintype X] (i : I) (f : (I → X) → Nat) :
    (∑ z, ∑ x, f (Function.update z i x)) = (∑ z, f z)*Fintype.card X := by
  classical
  let e := swapAt (X:=X) i
  calc
    _ = ∑ p, f (e p).1 := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ p : (I→X)×X, f p.1 := e.sum_comp (fun p => f p.1)
    _ = _ := by simp [Fintype.sum_prod_type,Nat.mul_comm,Finset.sum_mul]

/-- A cover indexed by finite records, with a possibly different designated
coordinate for each record. -/
theorem fiber_count [Fintype I] [DecidableEq I] [Fintype J] [Fintype X] [Nonempty X]
    (i : J → I) (event : J → (I→X) → Prop) (M : Nat)
    (all : ∀ z, ∃ r, event r z)
    (fiber : ∀ r z, (∑ x, hits (event r (Function.update z (i r) x))) ≤ M) :
    Fintype.card X ≤ Fintype.card J * M := by
  classical
  let Z := I→X
  have total (z : Z) : 1 ≤ ∑ r, hits (event r z) := by
    obtain ⟨r,hr⟩ := all z
    calc 1 = hits (event r z) := by simp [hits,hr]
         _ ≤ _ := Finset.single_le_sum (f:=fun t => hits (event t z)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have count_all : Fintype.card Z ≤ ∑ r, ∑ z, hits (event r z) := by
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun z _ => total z)
  have per (r : J) : (∑ z, hits (event r z))*Fintype.card X ≤ Fintype.card Z*M := by
    rw [← count_update (i r)]
    simpa [Z,Nat.mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun z _ => fiber r z)
  have full : Fintype.card Z * Fintype.card X ≤ ∑ _r : J, Fintype.card Z * M := by
    apply (Nat.mul_le_mul_right (Fintype.card X) count_all).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (s:=Finset.univ) (fun r _ => per r)
  have bound : Fintype.card Z * Fintype.card X ≤ Fintype.card Z * (Fintype.card J*M) := by
    simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using full
  exact Nat.le_of_mul_le_mul_left bound Fintype.card_pos

/-- All finite samples from a torsion group obey the bound implied by its
actual WN grammar and a bound on the solutions of positive equations. -/
theorem torsion_count_of_law [Finite T] [Nonempty T] (e : T → G)
    (law : WellNestedWordProblem.Exchange.TorsionRecord.TorsionRecordLaw e) (len : G→Nat) (norm : ∀ u, len (value e u) ≤ u.length) :
    ∃ (k n b d : Nat) (hn : 0<n), ∀ (X : Type) [Fintype X] [Nonempty X] (w : Nat) (hw : 0<w) (spell : X → Fin w → T),
      (∀ z : Fin (n*w) → X, let hr := Nat.mul_pos hn hw
        ∃ t : Nat, 0<t ∧ value e ((segment (periodic hr (tagged hw hr spell z)) 0 (n*w)).map Prod.fst)^t=1) →
      ∀ (M : Nat), (∀ P : List (Symbol G), Symbol.var false ∉ P → 0<degree P → degree P≤k →
        WellNestedWordProblem.Exchange.Positive.cost len P ≤ d*(n*w+1) →
        (∑ x, hits (WellNestedWordProblem.Exchange.Mixed.read (value e (block hw spell x)) P = 1)) ≤ M) →
      Fintype.card X ≤ (b * ((n*w)*(n*w))^k * (n*w)) * M := by
  obtain ⟨k,n,bank,hn,choose⟩ := cover_of_law e law
  let d := (bank.map List.length).sum
  have maxlen (i : Fin bank.length) : bank[i].length ≤ d := by
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨bank[i],List.getElem_mem _,rfl⟩)
  refine ⟨k,n,bank.length,d,hn,?_⟩
  intro X _ _ w hw spell tors M eqBound
  let R := n*w
  have hr : 0<R := Nat.mul_pos hn hw
  let ev (r : Record bank.length k R) (z : Fin R → X) := Active bank w r ∧ UnitRecord e bank hr hw spell r z
  have h := fiber_count Prod.snd ev M (fun z => choose X w hw spell z (tors z)) (by
    intro r z
    by_cases active : Active bank w r
    · obtain ⟨P,pos,low,top,cost,shape⟩ := fibers e len norm bank hr hw (dvd_mul_left _ _) spell r active z
      simpa only [ev,active,true_and,shape] using eqBound _ pos low top (cost.trans (Nat.mul_le_mul_right _ (maxlen _)))
    · simp [ev,active,hits])
  simpa [Record, Key, R] using h

theorem torsion_count [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {word | value e word=1}) (len : G→Nat) (norm : ∀ u, len (value e u) ≤ u.length) :
    ∃ (k n b d : Nat) (hn : 0<n), ∀ (X : Type) [Fintype X] [Nonempty X] (w : Nat) (hw : 0<w) (spell : X → Fin w → T),
      (∀ z : Fin (n*w) → X, let hr := Nat.mul_pos hn hw
        ∃ t : Nat, 0<t ∧ value e ((segment (periodic hr (tagged hw hr spell z)) 0 (n*w)).map Prod.fst)^t=1) →
      ∀ (M : Nat), (∀ P : List (Symbol G), Symbol.var false ∉ P → 0<degree P → degree P≤k →
        WellNestedWordProblem.Exchange.Positive.cost len P ≤ d*(n*w+1) →
        (∑ x, hits (WellNestedWordProblem.Exchange.Mixed.read (value e (block hw spell x)) P = 1)) ≤ M) →
      Fintype.card X ≤ (b * ((n*w)*(n*w))^k * (n*w)) * M :=
  torsion_count_of_law e (WellNestedWordProblem.Exchange.TorsionRecord.torsion_record e wn) len norm

#print axioms torsion_count
end WellNestedWordProblem.Exchange.TorsionCount
