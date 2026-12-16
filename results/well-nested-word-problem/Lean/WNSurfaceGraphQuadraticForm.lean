import WNSurfaceGraphCrossForm
import WNSurfaceGraphApartForm
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {I:Type}

noncomputable def normalForm (w:Word I) (q:Quadratic w) : Normal w := by
  classical
  cases (cuts w q).some with
  | empty e =>
    subst w
    exact ⟨[],by simp [keys],fun _ h=>False.elim (List.not_mem_nil h),Nielsen.refl I,fun _ _ _=>rfl,fun _=>rfl⟩
  | apart a L R e ql qr outside sep =>
    subst w
    exact apartForm a L R (normalForm L ql) (normalForm R qr) outside sep
  | cross a b L M N P e qrest ha hb ne =>
    subst w
    exact crossForm a b L M N P (normalForm _ qrest) ha hb ne
termination_by w.length
decreasing_by all_goals rw [e]; simp only [List.length_cons,List.length_append]; omega

#print axioms normalForm
end WellNestedWordProblem.SurfaceGraph.Polygon
