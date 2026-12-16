import WNSurfaceGraphModels
/-! Cutting a pair of crossing, oppositely oriented sides from an
orientable polygon extracts one standard handle. The change of the
two generators is invertible and fixes all other side generators. -/
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
variable {G H:Type} [Group G] [Group H]

def between (a b c:G) := c*b*a
def handleChange (a b c:G) : (G×G) ≃ (G×G) where
  toFun p := let r:=between a b c; (p.1*a*r⁻¹, r*p.2*b*a*r⁻¹)
  invFun p := let r:=between a b c; (p.1*r*a⁻¹, r⁻¹*p.2*r*a⁻¹*b⁻¹)
  left_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> simp [mul_assoc]
  right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> simp [mul_assoc]

theorem crossing (a b c d x y:G) :
    x*a*y*b*x⁻¹*c*y⁻¹*d =
      let p:=handleChange a b c (x,y)
      cross p.1 p.2*(between a b c*d) := by
  change _=cross (x*a*(c*b*a)⁻¹) ((c*b*a)*y*b*a*(c*b*a)⁻¹)*((c*b*a)*d)
  unfold cross; group

theorem natural (f:G→*H) (a b c:G) (p:G×G) :
    pairMap f (handleChange a b c p)=handleChange (f a) (f b) (f c) (pairMap f p) := by
  simp [handleChange,between,pairMap]

/-- The free handle pair and the remaining polygonal word parameterize
precisely all assignments satisfying the original polygon relation. -/
def crossingSolutions (a b c d:G) :
    {p:G×G // p.1*a*p.2*b*p.1⁻¹*c*p.2⁻¹*d=1} ≃
      {p:G×G // cross p.1 p.2*(between a b c*d)=1} where
  toFun p := ⟨handleChange a b c p.1,(crossing a b c d _ _).symm.trans p.property⟩
  invFun p := ⟨(handleChange a b c).symm p.1,by rw [crossing]; simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using p.property⟩
  left_inv p := Subtype.ext ((handleChange a b c).symm_apply_apply p.1)
  right_inv p := Subtype.ext ((handleChange a b c).apply_symm_apply p.1)
end WellNestedWordProblem.SurfaceGraph.Polygon
