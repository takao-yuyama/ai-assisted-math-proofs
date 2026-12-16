import WellNestedWordProblem.MalnormalSpecialQuotients.TreeWallChartsFromActions
import WellNestedWordProblem.MalnormalSpecialQuotients.SingleEdgeAcylindricity

/-! A one-to-one equivariant matching on one edge extends to the
whole geometric edge orbit. The absence of inversions handles the
two orders of its endpoints. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V W K : Type} [GroupLaw G] [MulAction G V] [MulAction G W]
variable {X : SimpleGraph V} {a b : V} [MulAction (edgeGroup G a b) K]
variable (π : W→V) (natural : ∀ (g : G) w,π (g • w)=g • π w)
variable (f g : K ↪ W)

def edgeOrbitMatching (x y : W) : Prop :=
  ∃ (h : G) (k : K),(x=h • f k ∧ y=h • g k) ∨ (x=h • g k ∧ y=h • f k)

theorem edge_orbit_matching_moves (h : G) (x y : W) :
    edgeOrbitMatching (G:=G) f g (h • x) (h • y) ↔ edgeOrbitMatching (G:=G) f g x y := by
  have forward (t : G) {u v : W} (e : edgeOrbitMatching (G:=G) f g u v) : edgeOrbitMatching (G:=G) f g (t • u) (t • v) := by
    obtain ⟨s,k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
    · exact ⟨t*s,k,.inl ⟨(mul_smul ..).symm,(mul_smul ..).symm⟩⟩
    · exact ⟨t*s,k,.inr ⟨(mul_smul ..).symm,(mul_smul ..).symm⟩⟩
  exact ⟨fun h' => by simpa only [inv_smul_smul] using forward h⁻¹ h',forward h⟩

variable (atF : ∀ k,π (f k)=a) (atG : ∀ k,π (g k)=b)
variable (moveF : ∀ (h : edgeGroup G a b) k,f (h • k)=h.val • f k)
variable (moveG : ∀ (h : edgeGroup G a b) k,g (h • k)=h.val • g k)

include natural atF atG moveF moveG in
theorem translate_of_edge_match_is_unique
    {s t : G} {x y : K} (first : s • f x=t • f y) (second : π (s • g x)=π (t • g y)) :
    s • g x=t • g y := by
  have sameF := congrArg π first
  rw [natural,natural,atF,atF] at sameF
  rw [natural,natural,atG,atG] at second
  let k : edgeGroup G a b := ⟨t⁻¹*s,by
    change (t⁻¹*s) • a=a ∧ (t⁻¹*s) • b=b
    rw [mul_smul,mul_smul,sameF,second,inv_smul_smul,inv_smul_smul]
    exact ⟨rfl,rfl⟩⟩
  have reads : k • x=y := by
    apply f.injective
    rw [moveF]
    change (t⁻¹*s) • f x=f y
    rw [mul_smul,first,inv_smul_smul]
  have aligned : g (k • x)=t⁻¹ • (s • g x) := (moveG k x).trans (mul_smul ..)
  rw [reads] at aligned
  rw [←smul_inv_smul t (s • g x)]
  exact congrArg (t • ·) aligned.symm

include natural atF atG moveF moveG in
def wallMatchesOfEdgeOrbit (edge : X.Adj a b)
    (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X) :
    WallMatches X (fun v=>{w : W // π w=v}) where
  related x y := edgeOrbitMatching (G:=G) f g x.2.val y.2.val
  edge := by
    rintro ⟨u,x,hx⟩ ⟨v,y,hy⟩ ⟨s,k,⟨first,last⟩|⟨first,last⟩⟩
    · change X.Adj u v
      change x=s • f k at first
      change y=s • g k at last
      rw [←hx,←hy,first,last,natural,natural,atF,atG]
      exact moves s edge
    · change X.Adj u v
      change x=s • g k at first
      change y=s • f k at last
      rw [←hx,←hy,first,last,natural,natural,atG,atF]
      exact moves s edge.symm
  symm := by
    rintro x y ⟨s,k,h|h⟩
    · exact ⟨s,k,.inr ⟨h.2,h.1⟩⟩
    · exact ⟨s,k,.inl ⟨h.2,h.1⟩⟩
  atMostOne := by
    intro u v x y z left right
    obtain ⟨g₀,j,⟨first,second⟩|⟨first,second⟩⟩ := left <;>
      obtain ⟨g₁,k,⟨third,fourth⟩|⟨third,fourth⟩⟩ := right
    · have back : π (g₀ • g j)=π (g₁ • g k) :=
        (congrArg π second).symm.trans (y.property.trans (z.property.symm.trans (congrArg π fourth)))
      have same := translate_of_edge_match_is_unique π natural f g atF atG moveF moveG (first.symm.trans third) back
      exact Subtype.ext (second.trans (same.trans fourth.symm))
    · have back : π (g₀ • g j)=π (g₁ • f k) :=
        (congrArg π second).symm.trans (y.property.trans (z.property.symm.trans (congrArg π fourth)))
      have fore := congrArg π (first.symm.trans third)
      rw [natural,natural,atF,atG] at fore
      rw [natural,natural,atG,atF] at back
      exact (safe (g₁⁻¹*g₀) edge (by rw [mul_smul,fore,inv_smul_smul])
        (by rw [mul_smul,back,inv_smul_smul])).elim
    · have back : π (g₀ • f j)=π (g₁ • g k) :=
        (congrArg π second).symm.trans (y.property.trans (z.property.symm.trans (congrArg π fourth)))
      have fore := congrArg π (first.symm.trans third)
      rw [natural,natural,atG,atF] at fore
      rw [natural,natural,atF,atG] at back
      exact (safe (g₁⁻¹*g₀) edge (by rw [mul_smul,back,inv_smul_smul])
        (by rw [mul_smul,fore,inv_smul_smul])).elim
    · have back : π (g₀ • f j)=π (g₁ • f k) :=
        (congrArg π second).symm.trans (y.property.trans (z.property.symm.trans (congrArg π fourth)))
      let align : edgeGroup G b a≃*edgeGroup G a b := MulEquiv.subgroupCongr (inf_comm ..)
      let _ : MulAction (edgeGroup G b a) K := MulAction.compHom K align.toMonoidHom
      have moveG' (h : edgeGroup G b a) (k : K) : g (h • k)=h.val • g k :=
        moveG (align h) k
      have moveF' (h : edgeGroup G b a) (k : K) : f (h • k)=h.val • f k :=
        moveF (align h) k
      have same := translate_of_edge_match_is_unique π natural g f atG atF moveG' moveF'
        (first.symm.trans third) back
      exact Subtype.ext (second.trans (same.trans fourth.symm))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.wallMatchesOfEdgeOrbit
