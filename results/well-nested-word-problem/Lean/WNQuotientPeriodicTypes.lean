import WNQuotientPhysicalSlots
import ThreeTreeBias

/-! A bounded-hole region has finitely many substitution types, including
the order in which its slots occur in the ambient word. This palette
does not involve the lengths of the word or of the separating detector. -/
namespace WellNestedWordProblem.Quotient.PeriodicTypes
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionPartition
  WellNestedWordProblem.Quotient.LinearPorts WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.Focus WellNestedWordProblem.Quotient.SlotTemplate WellNestedWordProblem.Quotient.PhysicalSlots
open WellNestedWordProblem.ThreeTree.Grammar (listsUpTo listsUpTo_full)
variable {N T : Type} {G : Grammar T N}

abbrev Profile (N : Type) := N × List N × List (List Variable) × List Nat
def profile (p c : Piece G) : Profile N := (p.root,p.ports,shape p.terms,ids (template p c).flatten)

theorem shape_flat (ts : List (Term T)) : (shape ts).flatten=vars ts := by
  have one (t : Term T) : (split t).after.map Prod.fst=vars [t] := by
    induction t with
    | nil => rfl
    | cons a as ih => cases a <;> simpa [split,vars] using ih
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (split t).after.map Prod.fst++(shape ts).flatten=_
    rw [one,ih]; simp [vars]

private theorem component_bound (rank : ∀A,G.arity A≤k) {p : Piece G} (lin : Linear p) (two : p.ports.length≤2)
    {vs : List Variable} (mem : vs∈shape p.terms) :
    vs.length≤2*k ∧ ∀v∈vs,v.1<2 ∧ v.2<k := by
  have sub : vs.Sublist (vars p.terms) := by rw [←shape_flat]; exact List.sublist_flatten_of_mem mem
  have cap : MCFG.value G.arity p.ports≤2*k := by
    have aux (xs : List N) : MCFG.value G.arity xs≤xs.length*k := by
      induction xs with | nil => simp | cons a ss ih => simp only [MCFG.value_cons,List.length_cons,Nat.succ_mul]; have := rank a; omega
    exact (aux _).trans (Nat.mul_le_mul_right _ two)
  refine ⟨sub.length_le.trans ((budget_of_linear lin).trans cap),?_⟩
  intro v hv
  have b := lin.mem_iff.mp (sub.subset hv)
  obtain ⟨pair,hp,hm⟩ := List.mem_flatMap.mp b
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  exact ⟨(List.mem_zipIdx' hp).1.trans_le two,(List.mem_range.mp hj).trans_le (rank pair.1)⟩

noncomputable def palette [Fintype N] (k : Nat) : Finset (Profile N) := by
  classical
  let names : Finset N := Finset.univ
  let vars := (List.range 2).flatMap (fun i => (List.range k).map (fun j => (i,j)))
  let part := listsUpTo vars (2*k)
  exact names ×ˢ (listsUpTo names.toList 2).toFinset ×ˢ (listsUpTo part k).toFinset ×ˢ
    (listsUpTo (List.range (3*k)) (3*k)).toFinset

theorem profile_mem [Fintype N] {k : Nat} (rank : ∀A,G.arity A≤k) {p c top : Piece G} (out : Around p top c)
    (lin : Linear p) (two : p.ports.length≤2) : profile p c∈palette k := by
  classical
  have width := WellNestedWordProblem.Quotient.LiteralSlots.width rank (budget_of_linear lin) two
  have order := occurs_once p top c out
  simp only [profile,palette,Finset.mem_product,Finset.mem_univ,true_and,List.mem_toFinset]
  refine ⟨listsUpTo_full _ _ _ two (by simp),?_,?_⟩
  · apply listsUpTo_full
    · simpa [shape] using p.sound.1.trans_le (rank _)
    · intro vs hv
      have b := component_bound rank lin two hv
      apply listsUpTo_full _ _ _ b.1
      intro v mem
      exact List.mem_flatMap.mpr ⟨v.1,List.mem_range.mpr (b.2 v mem).1,
        List.mem_map.mpr ⟨v.2,List.mem_range.mpr (b.2 v mem).2,rfl⟩⟩
  · apply listsUpTo_full
    · simpa only [order.length_eq,List.length_range] using width
    · intro j hj
      exact List.mem_range.mpr ((List.mem_range.mp (order.mem_iff.mp hj)).trans_le width)

#print axioms profile_mem
end WellNestedWordProblem.Quotient.PeriodicTypes
