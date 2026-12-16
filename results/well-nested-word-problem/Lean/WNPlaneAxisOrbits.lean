import WNPlaneAxes

/-! Choose one of a finite list of directions in each conjugacy orbit. -/
namespace WNPlane.Axes
open MullerSchupp.ParentCosets (Related)
attribute [local instance] WNPlane.projectInstance
variable {G J : Type} [Group G]

def ConjugateDirection (a : J→G) (j k : J) := ∃x:G,Related (push x (a j)) (a k)

private theorem orbit_refl (a : J→G) (j : J) : ConjugateDirection a j j :=
  ⟨1,by rw [push_one]; exact MullerSchupp.ParentCosets.related_refl _⟩

private theorem orbit_symm {a : J→G} {j k : J} (h : ConjugateDirection a j k) : ConjugateDirection a k j := by
  obtain ⟨x,rel⟩ := h
  have v := push_related x⁻¹ (MullerSchupp.ParentCosets.related_symm rel)
  rw [push_push,inv_mul_cancel,push_one] at v
  exact ⟨x⁻¹,v⟩

private theorem orbit_trans {a : J→G} {i j k : J} (h : ConjugateDirection a i j) (g : ConjugateDirection a j k) :
    ConjugateDirection a i k := by
  obtain ⟨x,v⟩ := h; obtain ⟨y,w⟩ := g
  exact ⟨y*x,(push_push y x (a i)) ▸ MullerSchupp.ParentCosets.related_trans (push_related y v) w⟩

def orbitSetoid (a : J→G) : Setoid J where
  r := ConjugateDirection a
  iseqv := ⟨orbit_refl a,orbit_symm,orbit_trans⟩

abbrev Orbits (a : J→G) := Quotient (orbitSetoid a)
noncomputable def representative (a : J→G) (j : Orbits a) : G := a j.out

theorem representatives_distinct (a : J→G) : Distinct (representative a) := by
  intro i j x e
  have eq : Quotient.mk (orbitSetoid a) i.out=Quotient.mk (orbitSetoid a) j.out := Quotient.sound ⟨x,e⟩
  exact i.out_eq.symm.trans (eq.trans j.out_eq)

theorem cover_orbits (a : J→G) (j : J) :
    ∃x:G,Related (push x (a j)) (representative a (Quotient.mk (orbitSetoid a) j)) := by
  let c := Quotient.mk (orbitSetoid a) j
  exact Quotient.exact (c.out_eq.symm : Quotient.mk (orbitSetoid a) j=Quotient.mk (orbitSetoid a) c.out)

#print axioms representatives_distinct
end WNPlane.Axes
