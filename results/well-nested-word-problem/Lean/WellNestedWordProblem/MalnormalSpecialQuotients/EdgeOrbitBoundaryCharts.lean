import WellNestedWordProblem.MalnormalSpecialQuotients.OneEdgeWallMatches

/-! Ports on one representative edge extend over its orbit.
Checking wall readings on the representative ports suffices,
because two transports of the same edge differ by its stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.Geometry
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V W P S K : Type} [GroupLaw G] [MulAction G V] [MulAction G W] [MulAction G P]
variable {X : SimpleGraph V} {a b : V} [MulAction (edgeGroup G a b) K]
variable (wp : W→V) (pp : P→V) (sign : W→P→Bool)
variable (wallProj : ∀ (g : G) w,wp (g • w)=g • wp w)
variable (siteProj : ∀ (g : G) x,pp (g • x)=g • pp x)
variable (moves : ∀ (g : G) w x,sign (g • w) (g • x)=sign w x)
variable (f g : K↪W) (p q : S→P)
variable (fIn : ∀ k,wp (f k)=a) (gIn : ∀ k,wp (g k)=b)
variable (pIn : ∀ x,pp (p x)=a) (qIn : ∀ x,pp (q x)=b)
variable (fMove : ∀ (h : edgeGroup G a b) k,f (h • k)=h.val • f k)
variable (gMove : ∀ (h : edgeGroup G a b) k,g (h • k)=h.val • g k)
variable (read : ∀ k x,sign (f k) (p x)=sign (g k) (q x))

def edgeOrbitBoundary (G : Type) [Group G] [MulAction G P] (p q : S→P) (x y : P) : Prop :=
  ∃ (h : G) (t : S),(x=h • p t ∧ y=h • q t) ∨ (x=h • q t ∧ y=h • p t)

theorem edge_orbit_boundary_symm (x y : P) :
    edgeOrbitBoundary G p q x y ↔ edgeOrbitBoundary G p q y x :=
  ⟨fun ⟨h,s,t⟩=>⟨h,s,t.elim (fun t=>.inr ⟨t.2,t.1⟩) (fun t=>.inl ⟨t.2,t.1⟩)⟩,
   fun ⟨h,s,t⟩=>⟨h,s,t.elim (fun t=>.inr ⟨t.2,t.1⟩) (fun t=>.inl ⟨t.2,t.1⟩)⟩⟩

theorem edge_orbit_boundary_natural (h : G) (x y : P) :
    edgeOrbitBoundary G p q (h • x) (h • y) ↔ edgeOrbitBoundary G p q x y := by
  have forward (h : G) {x y : P} (found : edgeOrbitBoundary G p q x y) :
      edgeOrbitBoundary G p q (h • x) (h • y) := by
    obtain ⟨k,s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := found
    · exact ⟨h*k,s,.inl ⟨(mul_smul ..).symm,(mul_smul ..).symm⟩⟩
    · exact ⟨h*k,s,.inr ⟨(mul_smul ..).symm,(mul_smul ..).symm⟩⟩
  exact ⟨fun h' => by simpa only [inv_smul_smul] using forward h⁻¹ h',forward h⟩

include moves read in
private theorem reads_with_same_transport
    (t : G) (k : K) (x : S) :
    sign (t • f k) (t • p x)=sign (t • g k) (t • q x) := by
  rw [moves,moves,read]

include moves fMove gMove read in
private theorem reads_with_aligned_transport
    (u t : G) (k : K) (x : S) (left : u • a=t • a) (right : u • b=t • b) :
    sign (u • f k) (t • p x)=sign (u • g k) (t • q x) := by
  let h : edgeGroup G a b := ⟨t⁻¹*u,by
    change (t⁻¹*u) • a=a ∧ (t⁻¹*u) • b=b
    rw [mul_smul,mul_smul,left,right,inv_smul_smul,inv_smul_smul]
    exact ⟨rfl,rfl⟩⟩
  have moveL : t • f (h • k)=u • f k := by
    rw [fMove]
    change t • ((t⁻¹*u) • f k)=_
    rw [mul_smul,smul_inv_smul]
  have moveR : t • g (h • k)=u • g k := by
    rw [gMove]
    change t • ((t⁻¹*u) • g k)=_
    rw [mul_smul,smul_inv_smul]
  rw [←moveL,←moveR]
  exact reads_with_same_transport sign moves f g p q read t (h • k) x

include wallProj siteProj moves fIn gIn pIn qIn fMove gMove read in
theorem matched_wall_reads_on_translated_ports (safe : WithoutInversions G X) (edge : X.Adj a b)
    {w z : W} {x y : P} (atX : wp w=pp x) (atY : wp z=pp y)
    (joins : edgeOrbitMatching (G:=G) f g w z) (ports : edgeOrbitBoundary G p q x y) :
    sign w x=sign z y := by
  obtain ⟨s,k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := joins <;> obtain ⟨t,r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ports
  all_goals simp only [wallProj,siteProj,fIn,gIn,pIn,qIn] at atX atY
  · exact reads_with_aligned_transport sign moves f g p q fMove gMove read s t k r atX atY
  · exact (safe (t⁻¹*s) edge (by rw [mul_smul,atX,inv_smul_smul]) (by rw [mul_smul,atY,inv_smul_smul])).elim
  · exact (safe (t⁻¹*s) edge (by rw [mul_smul,atY,inv_smul_smul]) (by rw [mul_smul,atX,inv_smul_smul])).elim
  · exact (reads_with_aligned_transport sign moves f g p q fMove gMove read s t k r atY atX).symm

include siteProj pIn qIn in
theorem translated_ports_use_geometric_edge_orbit {x y : P} (hit : edgeOrbitBoundary G p q x y) :
    Cross G a b (pp x) (pp y) := by
  obtain ⟨s,k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hit
  · exact ⟨s,.inl ⟨by rw [siteProj,pIn],by rw [siteProj,qIn]⟩⟩
  · exact ⟨s,.inr ⟨by rw [siteProj,pIn],by rw [siteProj,qIn]⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.matched_wall_reads_on_translated_ports
