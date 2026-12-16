import WNSurfaceGraphAdmissibleCovers
namespace WellNestedWordProblem.SurfaceGraph.Seam
variable {I P J C:Type} [Fintype I] [Fintype J] [Fintype P]
variable (site:P→C) (port:J→P) (atVertex:J→I) (index:I→ℕ) (degree:J→ℕ)
variable (F:J→Type) [∀j,Finite (F j)] (d:P→ℕ)
local notation "tag" => portOf port atVertex index F

/-- All geometric directions receive the same total degree, including
at cylinders with one marked direction set aside. -/
theorem geometric_direction_mass (K:C→ℕ) (period:J→ℕ)
    (lifts:∀j,Nat.card (F j)*period j=index (atVertex j))
    (sync:∀j,period j*degree j=K (site (port j))) (n:ℕ)
    (mass:∀p,total port degree p=n*d p) (p:P) (r:Fin (d p)):
    Nat.card (Ends (direction tag d) ⟨p,r⟩)*K (site p)=(∏i,index i)*n*repeatSize d:=by
  classical
  rw [directional_count]
  have t:=port_count site port atVertex index degree F K period lifts sync p
  have copies_:d p*(repeatSize d/d p)=repeatSize d:=Nat.mul_div_cancel' (Finset.dvd_prod_of_mem d (Finset.mem_univ p))
  calc Nat.card (Ends tag p)*(repeatSize d/d p)*K (site p) =
       (Nat.card (Ends tag p)*K (site p))*(repeatSize d/d p):=by ac_rfl
       _=(_* (n*d p))*(repeatSize d/d p):=by rw [t,mass]
       _=(∏i,index i)*n*(d p*(repeatSize d/d p)):=by ac_rfl
       _=_:=by rw [copies_]

theorem geometric_direction_balance (K:C→ℕ) (positive:∀c,0<K c) (period:J→ℕ)
    (lifts:∀j,Nat.card (F j)*period j=index (atVertex j))
    (sync:∀j,period j*degree j=K (site (port j))) (n:ℕ)
    (mass:∀p,total port degree p=n*d p) (p q:Directions d) (eq:site p.1=site q.1):
    Nat.card (Ends (direction tag d) p)=Nat.card (Ends (direction tag d) q):=by
  obtain ⟨p,r⟩:=p;obtain ⟨q,s⟩:=q
  have h:=geometric_direction_mass site port atVertex index degree F d K period lifts sync n mass p r
  rw [show site p=site q from eq] at h
  exact Nat.eq_of_mul_eq_mul_right (positive _) (h.trans (geometric_direction_mass site port atVertex index degree F d K period lifts sync n mass q s).symm)
#print axioms geometric_direction_mass
end WellNestedWordProblem.SurfaceGraph.Seam
