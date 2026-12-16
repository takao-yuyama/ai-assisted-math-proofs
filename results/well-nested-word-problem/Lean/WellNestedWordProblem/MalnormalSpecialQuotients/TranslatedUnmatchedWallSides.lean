import WellNestedWordProblem.MalnormalSpecialQuotients.EdgeOrbitBoundaryCharts

/-! An unmatched wall is constant on the translated ports whenever
it has constant trace on the unmatched representative ports. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.Geometry MullerSchupp.GroupComparisons WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V W P S K : Type} [GroupLaw G] [MulAction G V] [MulAction G W] [MulAction G P]
variable {X : SimpleGraph V} {a b : V} [MulAction (edgeGroup G a b) S]
variable (wp : W→V) (pp : P→V) (sign : W→P→Bool)
variable (wallProj : ∀ (g : G) w,wp (g • w)=g • wp w)
variable (siteProj : ∀ (g : G) x,pp (g • x)=g • pp x)
variable (moves : ∀ (g : G) w x,sign (g • w) (g • x)=sign w x)
variable (f g : K↪W) (p q : S→P)
variable (fIn : ∀ k,wp (f k)=a) (gIn : ∀ k,wp (g k)=b)
variable (pIn : ∀ x,pp (p x)=a) (qIn : ∀ x,pp (q x)=b)
variable (pMove : ∀ (h : edgeGroup G a b) x,p (h • x)=h.val • p x)
variable (qMove : ∀ (h : edgeGroup G a b) x,q (h • x)=h.val • q x)
variable (source : ∀ w,wp w=a → w∉Set.range f → ∀ x y,sign w (p x)=sign w (p y))
variable (target : ∀ w,wp w=b → w∉Set.range g → ∀ x y,sign w (q x)=sign w (q y))

private def transportInEdgeGroup (s t : G) (sameA : s • a=t • a) (sameB : s • b=t • b) :
    edgeGroup G a b :=
  ⟨s⁻¹*t,by
    change (s⁻¹*t) • a=a ∧ (s⁻¹*t) • b=b
    rw [mul_smul,mul_smul,←sameA,←sameB,inv_smul_smul,inv_smul_smul]
    exact ⟨rfl,rfl⟩⟩

include wallProj siteProj moves fIn gIn pIn qIn pMove qMove source target in
theorem unmatched_wall_constant_on_translated_ports (safe : WithoutInversions G X) (edge : X.Adj a b)
    (w : W) {x y x' y' : P} (atX : wp w=pp x) (atX' : wp w=pp x') (other : pp y=pp y')
    (unmatched : ∀ z,wp z=pp y → ¬edgeOrbitMatching (G:=G) f g w z)
    (first : edgeOrbitBoundary G p q x y) (last : edgeOrbitBoundary G p q x' y') :
    sign w x=sign w x' := by
  obtain ⟨s,k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := first <;> obtain ⟨t,j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := last
  all_goals
    have aEq := atX.symm.trans atX'
    simp only [siteProj,pIn,qIn] at aEq other
  · let h := transportInEdgeGroup s t aEq other
    let v := s⁻¹ • w
    have wt : s • v=w := smul_inv_smul s w
    have atA : wp v=a := by
      change wp (s⁻¹ • w)=a
      rw [wallProj,atX,siteProj,pIn,inv_smul_smul]
    have miss : v∉Set.range f := by
      rintro ⟨r,eq⟩
      apply unmatched (s • g r) (by rw [wallProj,gIn,siteProj,qIn])
      exact ⟨s,r,.inl ⟨wt.symm.trans (congrArg (s • ·) eq.symm),rfl⟩⟩
    have same : s • p (h • j)=t • p j := by
      rw [pMove]
      change s • ((s⁻¹*t) • p j)=_
      rw [mul_smul,smul_inv_smul]
    rw [←wt,←same,moves,moves]
    exact source v atA miss k (h • j)
  · exact (safe (t⁻¹*s) edge (by rw [mul_smul,aEq,inv_smul_smul]) (by rw [mul_smul,other,inv_smul_smul])).elim
  · exact (safe (t⁻¹*s) edge (by rw [mul_smul,other,inv_smul_smul]) (by rw [mul_smul,aEq,inv_smul_smul])).elim
  · let h := transportInEdgeGroup s t other aEq
    let v := s⁻¹ • w
    have wt : s • v=w := smul_inv_smul s w
    have atB : wp v=b := by
      change wp (s⁻¹ • w)=b
      rw [wallProj,atX,siteProj,qIn,inv_smul_smul]
    have miss : v∉Set.range g := by
      rintro ⟨r,eq⟩
      apply unmatched (s • f r) (by rw [wallProj,fIn,siteProj,pIn])
      exact ⟨s,r,.inr ⟨wt.symm.trans (congrArg (s • ·) eq.symm),rfl⟩⟩
    have same : s • q (h • j)=t • q j := by
      rw [qMove]
      change s • ((s⁻¹*t) • q j)=_
      rw [mul_smul,smul_inv_smul]
    rw [←wt,←same,moves,moves]
    exact target v atB miss k (h • j)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.unmatched_wall_constant_on_translated_ports
