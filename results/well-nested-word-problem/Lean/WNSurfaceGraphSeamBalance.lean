import WNSurfaceGraphWeightedSeams
import WNSurfaceGraphSheetOrbits
namespace WellNestedWordProblem.SurfaceGraph.Seam
variable {P I J C:Type} [Fintype I] [Fintype J] [Finite P]
variable (site:P→C) (port:J→P) (atVertex:J→I) (index:I→ℕ) (degree:J→ℕ)
variable (F:J→Type) [∀j,Finite (F j)]

noncomputable def copies (index:I→ℕ) (v:I) := (∏i,index i)/index v
abbrev Lifted (p:J→I) (n:I→ℕ) (F:J→Type) := Σj,Fin (copies n (p j)) × F j
def portOf (a:Lifted atVertex index F) := port a.1
noncomputable def total (p:P) : ℕ := by classical exact ∑j:Ends port p,degree j.val

def overPort (p:P) : Ends (portOf port atVertex index F) p ≃
    (j:Ends port p) × (Fin (copies index (atVertex j.val)) × F j.val) where
  toFun | ⟨⟨j,loc⟩,id⟩=>⟨⟨j,id⟩,loc⟩
  invFun | ⟨⟨j,id⟩,loc⟩=>⟨⟨j,loc⟩,id⟩
  left_inv _:=rfl
  right_inv _:=rfl

/-- Replicate each covered vertex with a common total number of sheets.
After dividing at its own index, every incident family at a cyclic
vertex has cardinality proportional to its original total degree. -/
theorem port_count (K:C→ℕ) (period:J→ℕ)
    (lifts:∀j,Nat.card (F j)*period j=index (atVertex j)) (synchronized:∀j,period j*degree j=K (site (port j)))
    (p:P) : Nat.card (Ends (portOf port atVertex index F) p)*K (site p)=(∏i,index i)*total port degree p := by
  classical
  rw [Nat.card_congr (overPort port atVertex index F p),Nat.card_sigma,Finset.sum_mul,total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have div:index (atVertex j.val)∣∏i,index i := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have mul:copies index (atVertex j.val)*index (atVertex j.val)=∏i,index i := Nat.div_mul_cancel div
  have k:K (site p)=period j.val*degree j.val := (congrArg (fun q=>K (site q)) j.property).symm.trans (synchronized _).symm
  rw [Nat.card_prod,Nat.card_fin,k,mul_assoc,←mul_assoc (Nat.card _),lifts,←mul_assoc,mul]

theorem balanced_rotations (K:C→ℕ) (pos:∀c,0<K c) (period:J→ℕ)
    (lifts:∀j,Nat.card (F j)*period j=index (atVertex j)) (synchronized:∀j,period j*degree j=K (site (port j)))
    (balance:∀p q,site p=site q→total port degree p=total port degree q) (two:∀c,2≤depth site c) :
    ∃r:Equiv.Perm (Lifted atVertex index F),∀b,
      site (portOf port atVertex index F (r b))=site (portOf port atVertex index F b) ∧
      portOf port atVertex index F (r b)≠portOf port atVertex index F b := by
  apply rotate_ports _ _ two
  intro p q same
  apply Nat.eq_of_mul_eq_mul_right (pos (site q))
  have left:=port_count site port atVertex index degree F K period lifts synchronized p
  have right:=port_count site port atVertex index degree F K period lifts synchronized q
  rw [same,balance p q same] at left; exact left.trans right.symm

theorem from_deck {Q:Type} [Group Q] [Finite Q] (a:Q) :
    Nat.card (Schreier.Components a)*orderOf a=Nat.card Q := by
  simpa [Nat.card_prod] using Nat.card_congr (Schreier.positions a)

#print axioms balanced_rotations
end WellNestedWordProblem.SurfaceGraph.Seam
