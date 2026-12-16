import WNSurfaceGraphResiduePorts
namespace WellNestedWordProblem.SurfaceGraph.Seam
variable {P I J C:Type} [Fintype I] [Fintype J] [Fintype P]
variable (site:P→C) (port:J→P) (atVertex:J→I) (index:I→ℕ) (degree:J→ℕ)
variable (F:J→Type) [∀j,Finite (F j)] (d:P→ℕ)

/-- Equal sheet counts across base incidences yield proportional
boundary counts before resolving their cyclic cosets. -/
theorem residue_rotations (K:C→ℕ) (pos:∀c,0<K c) (period:J→ℕ)
    (lifts:∀j,Nat.card (F j)*period j=index (atVertex j)) (synced:∀j,period j*degree j=K (site (port j)))
    (mass:∀p q,site p=site q→total port degree p*d q=total port degree q*d p)
    (dp:∀p,0<d p) (two:∀c,2≤depth (whereAt site d) c) :
    let tag:=portOf port atVertex index F
    ∃r:Equiv.Perm (Lifted atVertex index F×Fin (repeatSize d)),∀b,
      site (tag (r b).1)=site (tag b.1) ∧ direction tag d (r b)≠direction tag d b := by
  let tag:=portOf port atVertex index F
  apply rotate_residues site tag d dp two
  intro p q same
  have hp:=port_count site port atVertex index degree F K period lifts synced p
  have hq:=port_count site port atVertex index degree F K period lifts synced q
  change Nat.card (Ends tag p)*K (site p)=_ at hp
  change Nat.card (Ends tag q)*K (site q)=_ at hq
  rw [same] at hp
  apply Nat.eq_of_mul_eq_mul_right (pos (site q))
  calc Nat.card (Ends tag p)*d q*K (site q)=(Nat.card (Ends tag p)*K (site q))*d q := by ac_rfl
       _ = (∏i,index i)*(total port degree p*d q) := by rw [hp,Nat.mul_assoc]
       _ = (Nat.card (Ends tag q)*K (site q))*d p := by rw [mass p q same,hq,Nat.mul_assoc]
       _ = Nat.card (Ends tag q)*d p*K (site q) := by ac_rfl

#print axioms residue_rotations
end WellNestedWordProblem.SurfaceGraph.Seam
