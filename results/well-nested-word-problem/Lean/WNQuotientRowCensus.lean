import WNQuotientGoodAddresses
import WNQuotientRowOverlay
import WNQuotientOwnerRows
import WNExchangeCells

/-! Each good chart occurrence owns disjoint terminal positions. This
interface expresses the physical measurements used to choose the
independent rows and the common mask on a heavy record. -/
namespace WellNestedWordProblem.Quotient.RowCensus
open WellNestedMCFG WellNestedWordProblem.Quotient.ChartPositions WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.TaggedGrammar
  WellNestedWordProblem.Quotient.GoodAddresses WellNestedWordProblem.Quotient.RowOverlay
open WellNestedWordProblem.Quotient.PhysicalOverlay (mask)
variable {U S N I:Type} {G:Grammar (Tag U S) N}

def selected (bits:List Bool) (w:List (U×Bool)) :=
  WellNestedWordProblem.ThreeTree.nsum (bits.zip w) (fun x=>if x.1 then WellNestedWordProblem.Exchange.Cells.vote x.2.2 else 0)

structure Census (c:Cut G) (base:Fin n→I) (word:I→List (U×Bool)) (l p M D b:Nat) where
  near : addresses c→Finset (Fin n)
  marks : addresses c→Fin n→Nat
  few : ∀q,(near q).card≤2*b
  seen : ∀q i,0 < marks q i→i∈near q
  heavy : ∀q,M≤∑i,marks q i
  upper : ∀q i,marks q i≤D
  rowCap : ∀i,(∑q,marks q i)≤p
  count : ∀q i,marks q i=selected (slice (mask (enclose c) q) i l) (word (base i))
  silent : ∀q i,i∉near q→∀v∈slice (mask (enclose c) q) i l,v=false
  shape : ∀(q:addresses c) (i:Fin n),∃(pre:Nat) (spans:List (Nat×Nat×Nat)),spans.length≤b ∧
    slice (mask (enclose c) q) i l=List.replicate pre false++spans.flatMap
      (fun v=>List.replicate v.2.1 true++List.replicate v.2.2 false)

def exponent (b D p:Nat) := (3*D)*(p*2^(2*b+1))

theorem owners {c:Cut G} {z:Fin n→I} {word:I→List (U×Bool)} {l p M D b:Nat}
    (data:Census c z word l p M D b) (npos:0<n) (mpos:0<M) (plenty:n≤3*D*(addresses c).card) :
    ∃(S:Finset (Fin n)) (owner:S→addresses c),S.Nonempty ∧ n ≤ exponent b D p*S.card ∧
      ∀i:S,M≤2*b*data.marks (owner i) i ∧ ∀j∈S,j≠i.val→j∉data.near (owner i) := by
  obtain ⟨sel,owner,many,apart⟩ := WellNestedWordProblem.Quotient.OwnerRows.select data.near data.marks (2*b) M p mpos
    data.few data.seen data.heavy data.rowCap
  have cap : n ≤ exponent b D p*sel.card :=
    plenty.trans (by simpa [exponent,Nat.mul_assoc] using Nat.mul_le_mul_left (3*D) many)
  have has : sel.Nonempty := by by_contra! empty; rw [empty,Finset.card_empty,Nat.mul_zero] at cap; omega
  exact ⟨sel,owner,has,cap,fun i=>⟨(apart i).2.1,(apart i).2.2⟩⟩

#print axioms owners
end WellNestedWordProblem.Quotient.RowCensus
