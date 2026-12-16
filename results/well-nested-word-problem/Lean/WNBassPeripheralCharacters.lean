import WNBassVertexMultiwords
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V H:Type} [Group G] [CommGroup H] {t:Rooted V} {a:Action G V t}
variable (d:Domain a) (o:Orbit a) (z:∀q,Rim (a:=a) (representative d q))
theorem extends_character (no:NoInversion a) (span:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=w)
    (χ:Fix a (d.point o)→*H) (kills:∀i:Ports d o,χ (valueAtPort d o z i)=1) :
    ∃σ:G→*H,∀x:Fix a (d.point o),σ x=χ x := by
  classical
  let f:LabelFamily (Z:=H) d:=Function.update (fun v=>1) o χ
  have atO:f o=χ:=by simp [f]
  have trivial_at (v:Orbit a) (x:Fix a (d.point v)) (h:∀k:v=o,χ (k ▸ x)=1) : f v x=1 := by
    by_cases eq:v=o
    · subst v; rw [atO]; exact h rfl
    · simp [f,Function.update_of_ne eq]
  have ok:Agreement f (fun _=>1):=by
    apply cyclic_agreement _ _ z span
    intro q
    have l:=trivial_at _ (leftRim d _ (z q)) (fun h=>kills (.inl ⟨q,h⟩))
    have r:=trivial_at _ (rightRim d _ (z q)) (fun h=>kills (.inr ⟨q,h⟩))
    simp only [l,r,one_mul,inv_one]
  refine ⟨develop (agreedLabels f _ no ok),fun x=>?_⟩
  have eq:=develops_stabilizer f _ no ok o x
  dsimp only at eq
  rw [atO] at eq
  simpa only [mul_comm _ (χ x),mul_assoc,mul_inv_cancel,mul_one] using eq

theorem finite_characters [Group.FG G] [Finite H] : Finite (G→*H) := by
  obtain ⟨X,finite,f,onto⟩:=Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG G›
  let record (χ:G→*H) (x:X):=χ (f (FreeGroup.of x))
  apply Finite.of_injective record
  intro χ ψ eq
  have pre:χ.comp f=ψ.comp f:=by apply FreeGroup.ext_hom; intro x; exact congrFun eq x
  ext g
  obtain ⟨w,rfl⟩:=onto g
  exact DFunLike.congr_fun pre w

#print axioms extends_character
end WellNestedWordProblem.BassSerre.CyclicVertex
