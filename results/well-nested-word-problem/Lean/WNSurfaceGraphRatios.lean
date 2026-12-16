import WNPlaneCommensurator
import Mathlib.Algebra.Group.Conj
namespace WellNestedWordProblem.SurfaceGraph.Ratio
attribute [local instance] WNPlane.projectInstance
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
variable {G T:Type} [Group G] {ev:T→G}

def Same (x y:G) := IsConj x y ∨ IsConj x y⁻¹
private theorem invert {x y:G} (h:IsConj x y) : IsConj x⁻¹ y⁻¹ := by
  obtain ⟨a,h⟩ := isConj_iff.mp h; exact isConj_iff.mpr ⟨a,(_root_.conj_inv.symm.trans (congrArg Inv.inv h))⟩

theorem Same.symm {x y:G} (h:Same x y) : Same y x := by
  rcases h with pos|neg
  · exact Or.inl pos.symm
  · exact Or.inr (by simpa only [inv_inv] using (invert neg).symm)

theorem Same.trans {x y z:G} (h:Same x y) (k:Same y z) : Same x z := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.trans k)
  · exact Or.inr (h.trans k)
  · exact Or.inr (h.trans (invert k))
  · exact Or.inl (by simpa only [inv_inv] using h.trans (invert k))

def Match (x:G) (p:ℕ) (y:G) (q:ℕ) := Same (x^p) (y^q)

theorem scale {x y:G} {p q:ℕ} (m:Match x p y q) (k:ℕ) : Match x (p*k) y (q*k) := by
  rcases m with pos | neg
  · exact Or.inl (by simpa only [←pow_mul] using pos.pow k)
  · exact Or.inr (by simpa only [inv_pow,←pow_mul] using neg.pow k)

theorem chain {x y z:G} {a b c d:ℕ} (h:Match x a y b) (k:Match y c z d) : Match x (a*c) z (d*b) := by
  have left := scale h c
  have right := scale k b
  rw [Nat.mul_comm c b] at right
  exact Same.trans left right

theorem unique {x y:G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) (live:MullerSchupp.ParentCosets.InfiniteOrder x)
    {a b c d:ℕ} (h:Match x a y b) (k:Match x c y d) : a*d=c*b := by
  have left := scale h d
  have right := scale k b
  rw [Nat.mul_comm d b] at right
  have same : Same (x^(c*b)) (x^(a*d)) := (Same.trans left (Same.symm right)).symm
  rcases same with pos|neg
  · obtain ⟨g,eg⟩ := isConj_iff.mp pos
    apply WNPlane.balanced m wp x live (g:=g)
    left
    rw [←MullerSchupp.ParentCosets.conj_pow,WNPlane.natPow_project,WNPlane.natPow_project]
    exact eg.symm
  · obtain ⟨g,eg⟩ := isConj_iff.mp neg
    apply WNPlane.balanced m wp x live (g:=g)
    right
    rw [←MullerSchupp.ParentCosets.conj_pow,WNPlane.natPow_project,WNPlane.natPow_project]
    exact (inv_inv _).symm.trans (congrArg Inv.inv eg.symm)

def Common (x y:G) := ∃a b:ℕ,0<a ∧ 0<b ∧ Match x a y b
def classes (l:I→G) : Setoid I where
  r i j := Common (l i) (l j)
  iseqv := {
    refl := fun i=>⟨1,1,by decide,by decide,Or.inl (IsConj.refl _)⟩
    symm := by rintro _ _ ⟨a,b,ha,hb,h⟩; exact ⟨b,a,hb,ha,Same.symm h⟩
    trans := by rintro _ _ _ ⟨a,b,ha,hb,h⟩ ⟨c,d,hc,hd,k⟩; exact ⟨a*c,d*b,Nat.mul_pos ha hc,Nat.mul_pos hd hb,chain h k⟩ }

#print axioms unique
end WellNestedWordProblem.SurfaceGraph.Ratio
