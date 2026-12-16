import WNSurfaceGraphTargetLoops
namespace WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon Function
variable {I E H:Type} [Group H] (w:Multiword I E)
def firstTag (j:I) (h:0<(w j).length) : Tag w:=⟨j,⟨0,h⟩⟩

theorem row_shift (j:I) (n:ℕ) (i:Fin (w j).length) :
    (cyclicNext w)^[n] ⟨j,i⟩=⟨j,(finRotate (w j).length)^[n] i⟩ :=
  ((show Semiconj (Sigma.mk j) (finRotate (w j).length) (cyclicNext w) from fun _=>rfl).iterate_right n i).symm

theorem row_closes (j:I) (h:0<(w j).length) : ((cyclicNext w)^(w j).length) (firstTag w j h)=firstTag w j h := by
  let _ : NeZero (w j).length:=⟨h.ne'⟩
  rw [←(cyclicNext w).iterate_eq_pow]; change (cyclicNext w)^[(w j).length] ⟨j,(0:Fin _)⟩=_
  rw [row_shift,(rotate_closed _ _ _).mpr dvd_rfl]; rfl

theorem pointed_read (f:E→H) (j:I) (h:0<(w j).length) :
    read (cyclicNext w) (fun t=>lit f (cyclicDir w t)) (firstTag w j h) (w j).length=value f (w j) := by
  let _ : NeZero (w j).length:=⟨h.ne'⟩
  rw [←read_product]
  have vals (i:Fin (w j).length) : lit f (cyclicDir w ((cyclicNext w)^[i.val] (firstTag w j h)))=lit f ((w j).get i) := by
    change lit f (cyclicDir w ((cyclicNext w)^[i.val] ⟨j,(0:Fin _)⟩))=_
    rw [row_shift,rotate_iter]; simp [cyclicDir]
  rw [funext vals]
  change (List.ofFn (lit f ∘ (w j).get)).prod=_
  rw [←List.map_ofFn,List.ofFn_get]; rfl

#print axioms pointed_read
end WellNestedWordProblem.GraphPair.Whitehead
