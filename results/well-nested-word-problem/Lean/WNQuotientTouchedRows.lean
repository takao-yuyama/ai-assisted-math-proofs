import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

/-! A literal interval of a light region cannot contain an entire
heavy row. Every row touched by that interval therefore contains at
least one of its two endpoint positions. The rows need not be equally
long and the literals need not contain a mark where they touch. -/
namespace WellNestedWordProblem.Quotient.TouchedRows
open Finset
variable {J:Type} [Fintype J] [DecidableEq J]

structure Span where
  start : ℕ
  stop : ℕ
  deriving DecidableEq

def Span.sites (s:Span) := Finset.Ico s.start s.stop
def Span.hits (s r:Span) : Prop := ∃t,t∈s.sites ∧ t∈r.sites
noncomputable def near (row:J→Span) (parts:Finset Span) : Finset J := by
  classical exact parts.biUnion (fun s => Finset.univ.filter (fun j => s.hits (row j)))

theorem near_iff (row:J→Span) (parts:Finset Span) (j:J) :
    j∈near row parts ↔ ∃s∈parts,∃t,t∈s.sites ∧ t∈(row j).sites := by
  classical
  constructor
  · intro h
    obtain ⟨s,hs,hit⟩ := Finset.mem_biUnion.mp h
    exact ⟨s,hs,(Finset.mem_filter.mp hit).2⟩
  · rintro ⟨s,hs,hit⟩
    exact Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩

theorem endpoints (s r:Span) (h:s.hits r) (notFull:¬r.sites⊆s.sites) :
    s.start∈r.sites ∨ s.stop-1∈r.sites := by
  obtain ⟨x,hx,hr⟩ := h
  have a := Finset.mem_Ico.mp hx
  have b := Finset.mem_Ico.mp hr
  by_cases le:r.start≤s.start
  · exact Or.inl (Finset.mem_Ico.mpr ⟨le,by omega⟩)
  · right
    have hi:s.stop<r.stop := by
      by_contra! bound
      apply notFull
      intro t ht
      have h := Finset.mem_Ico.mp ht
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩

theorem bound_without_full (row:J→Span) (apart:∀i j t,t∈(row i).sites→t∈(row j).sites→i=j)
    (parts:Finset Span) (notFull:∀s∈parts,∀i,¬(row i).sites⊆s.sites) :
    (near row parts).card≤2*parts.card := by
  classical
  let cover (t:ℕ) := Finset.univ.filter (fun i:J => t∈(row i).sites)
  let hit (s:Span) := Finset.univ.filter (fun i:J => s.hits (row i))
  have unique (t:ℕ) : (cover t).card≤1 := Finset.card_le_one_iff.mpr
    (fun ha hb => apart _ _ t (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  have one (s:Span) (hs:s∈parts) : (hit s).card≤2 := by
    have sub : hit s⊆cover s.start∪cover (s.stop-1) := by
      intro j hj
      rcases endpoints s _ (Finset.mem_filter.mp hj).2 (notFull s hs j) with a|b
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp,a⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp,b⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (unique _) (unique _)))
  calc (near row parts).card ≤ ∑s∈parts,(hit s).card := Finset.card_biUnion_le
       _ ≤ ∑_s∈parts,2 := Finset.sum_le_sum one
       _ = 2*parts.card := by simp [Nat.mul_comm]

theorem marked_bound (row:J→Span) (apart:∀i j t,t∈(row i).sites→t∈(row j).sites→i=j)
    (parts:Finset Span) (marks:Finset ℕ) (p D b:ℕ) (long:D<p) (slots:parts.card≤b)
    (rows:∀i,p≤(marks∩(row i).sites).card) (light:(marks∩parts.biUnion Span.sites).card≤D) :
    (near row parts).card≤2*b := by
  apply le_trans (bound_without_full row apart parts ?_) (Nat.mul_le_mul_left 2 slots)
  intro s hs i sub
  have smaller : marks∩(row i).sites⊆marks∩parts.biUnion Span.sites :=
    fun _ h => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,Finset.mem_biUnion.mpr ⟨s,hs,sub (Finset.mem_inter.mp h).2⟩⟩
  exact (Nat.not_le_of_lt long) ((rows i).trans ((Finset.card_le_card smaller).trans light))

def equalRows (n width:ℕ) (i:Fin n) : Span := ⟨i.val*width,(i.val+1)*width⟩

theorem equal_disjoint (n width:ℕ) (i j:Fin n) (t:ℕ)
    (a:t∈(equalRows n width i).sites) (b:t∈(equalRows n width j).sites) : i=j := by
  have hi : i.val*width≤t ∧ t<(i.val+1)*width := Finset.mem_Ico.mp a
  have hj : j.val*width≤t ∧ t<(j.val+1)*width := Finset.mem_Ico.mp b
  apply Fin.ext
  by_contra! ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have le : (i.val+1)*width≤j.val*width := Nat.mul_le_mul_right width lt; omega
  · have le : (j.val+1)*width≤i.val*width := Nat.mul_le_mul_right width gt; omega

#print axioms marked_bound
end WellNestedWordProblem.Quotient.TouchedRows
