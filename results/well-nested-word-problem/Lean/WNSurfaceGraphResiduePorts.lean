import WNSurfaceGraphSeamBalance
namespace WellNestedWordProblem.SurfaceGraph.Seam
variable {P B C:Type} [Fintype P] [Finite B] (site:P→C) (tag:B→P) (d:P→ℕ)
noncomputable def repeatSize := ∏p,d p
abbrev Directions := (p:P) × Fin (d p)
def whereAt (p:Directions d) := site p.1
noncomputable def numbering (p:P) : Fin (d p) × Fin (repeatSize d/d p) ≃ Fin (repeatSize d) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem d (Finset.mem_univ p))))
noncomputable def direction (b:B×Fin (repeatSize d)) : Directions d :=
  ⟨tag b.1,((numbering d (tag b.1)).symm b.2).1⟩

noncomputable def byDirection (p:P) (r:Fin (d p)) :
    Ends (direction tag d) ⟨p,r⟩ ≃ Ends tag p × Fin (repeatSize d/d p) where
  toFun := by
    rintro ⟨⟨b,z⟩,eq⟩
    have base:tag b=p:=congrArg Sigma.fst eq
    subst p
    exact (⟨b,rfl⟩,((numbering d (tag b)).symm z).2)
  invFun := by
    rintro ⟨⟨b,eq⟩,z⟩
    subst p
    exact ⟨(b,numbering d (tag b) (r,z)),by simp [direction]⟩
  left_inv := by
    rintro ⟨⟨b,z⟩,eq⟩
    obtain rfl:p=tag b:=(congrArg Sigma.fst eq).symm
    have e:((numbering d (tag b)).symm z).1=r:=eq_of_heq (Sigma.mk.inj eq).2
    subst r
    apply Subtype.ext
    exact Prod.ext rfl ((numbering d (tag b)).apply_symm_apply z)
  right_inv := by
    rintro ⟨⟨b,hb⟩,z⟩
    subst p
    apply Prod.ext
    · rfl
    · change (((numbering d (tag b)).symm ((numbering d (tag b)) (r,z))).2)=z
      rw [Equiv.symm_apply_apply]

theorem directional_count (p:P) (r:Fin (d p)) :
    Nat.card (Ends (direction tag d) ⟨p,r⟩)=Nat.card (Ends tag p)*(repeatSize d/d p) := by
  simpa [Nat.card_prod] using Nat.card_congr (byDirection tag d p r)

/-- Ports of index greater than one split into the genuinely different
cosets at the cyclic vertex. Replication is uniform across whole pieces. -/
theorem rotate_residues (pos:∀p,0<d p) (two:∀c,2≤depth (whereAt site d) c)
    (prop:∀p q,site p=site q→Nat.card (Ends tag p)*d q=Nat.card (Ends tag q)*d p) :
    ∃r:Equiv.Perm (B×Fin (repeatSize d)),∀b,
      site (tag (r b).1)=site (tag b.1) ∧ direction tag d (r b)≠direction tag d b := by
  apply rotate_ports (whereAt site d) (direction tag d) two
  rintro ⟨p,i⟩ ⟨q,j⟩ same
  rw [directional_count,directional_count]
  have dp:d p*(repeatSize d/d p)=repeatSize d:=Nat.mul_div_cancel' (Finset.dvd_prod_of_mem d (Finset.mem_univ p))
  have dq:d q*(repeatSize d/d q)=repeatSize d:=Nat.mul_div_cancel' (Finset.dvd_prod_of_mem d (Finset.mem_univ q))
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pos p) (pos q))
  calc d p*d q*(Nat.card (Ends tag p)*(repeatSize d/d p)) =
       (Nat.card (Ends tag p)*d q)*(d p*(repeatSize d/d p)) := by ac_rfl
       _ = (Nat.card (Ends tag q)*d p)*(d q*(repeatSize d/d q)) := by rw [dp,dq,prop p q same]
       _ = d p*d q*(Nat.card (Ends tag q)*(repeatSize d/d q)) := by ac_rfl

#print axioms rotate_residues
end WellNestedWordProblem.SurfaceGraph.Seam
