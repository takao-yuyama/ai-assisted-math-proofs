import WNSurfaceGraphCoverCollapse
import WNSurfaceGraphRimWords
namespace WellNestedWordProblem.SurfaceGraph.Rim
open WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.SurfaceGraph.Polygon
variable {g b:ℕ} {A Q:Type} [Group A] [Group Q] [Finite Q]

theorem compare_boundary {B:Type} [Group B] (m:Model A g b) (n:Model B g b) (j:Fin b) :
    m.compare n (m.generators.boundary j)=n.generators.boundary j := by
  let f : A→*B := m.param.symm n.generators
  have e : m.generators.map f=n.generators := (m.apply f).symm.trans (m.param.apply_symm_apply _)
  exact congrArg (fun x:Data g b B=>x.boundary j) e

theorem free_boundary (m:Model A g (b+1)) (j:Fin (b+1)) :
    freePiece m (m.generators.boundary j)=(freeBasis g b).boundary j :=
  compare_boundary m (freeModel g b) j

def kernelEquiv {F:Type} [Group F] (e:F≃*A) (π:A→*Q) : (π.comp e.toMonoidHom).ker≃*π.ker where
  toFun k := ⟨e k.val,k.property⟩
  invFun k := ⟨e.symm k.val,by change π (e (e.symm k.val))=1; rw [e.apply_symm_apply]; exact k.property⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

noncomputable abbrev quotient (m:Model A g (b+1)) (π:A→*Q) := π.comp (freePiece m).symm.toMonoidHom
abbrev Carriers (m:Model A g (b+1)) (π:A→*Q) := Boundary (quotient m π) (words (g:=g) (b:=b))

/-- The complete peripheral multiword in a regular finite cover of a
marked compact orientable surface with boundary. Each boundary label
is a lift of the inverse of the oriented base boundary. -/
theorem covered_peripherals (m:Model A g (b+1)) (π:A→*Q) (sur:Function.Surjective π) :
    ∃(B:Type) (_ : Finite B) (basis:FreeGroup B≃*π.ker) (W:Carriers m π→Word B),
      Function.Bijective (letterAt W) ∧ ∀c,∃r:A,
        π r=(baseSheet c.snd)⁻¹ ∧ (basis (value FreeGroup.of (W c))).val =
          r*((m.generators.boundary (index c.fst))⁻¹)^orderOf (π (m.generators.boundary (index c.fst)))*r⁻¹ := by
  let φ := quotient m π
  have onto : Function.Surjective φ := sur.comp (freePiece m).symm.surjective
  obtain ⟨t,root⟩ := exists_tree φ onto
  let eqv := (Schreier.basis φ t root).trans (kernelEquiv (freePiece m).symm π)
  let W := fun c:Carriers m π=>collapse φ t (lifted φ words c)
  refine ⟨_,inferInstance,eqv,W,collapsed_bijective φ t _ (lifted_bijective φ _ complete),?_⟩
  intro c
  let q := baseSheet c.snd
  let r := (freePiece m).symm (path φ t q)
  refine ⟨r,path_image φ t root q,?_⟩
  have hv := orbit_value φ t root (words (g:=g) c.fst) c.snd
  have rim := peripheral (g:=g) c.fst
  have base := free_boundary m (index c.fst)
  have read : (freePiece m).symm (value FreeGroup.of (words (g:=g) c.fst))=(m.generators.boundary (index c.fst))⁻¹ := by
    rw [rim,←base,map_inv,MulEquiv.symm_apply_apply]
  have deck : φ (value FreeGroup.of (words (g:=g) c.fst))=(π (m.generators.boundary (index c.fst)))⁻¹ := by
    change π ((freePiece m).symm _)=_; rw [read,map_inv]
  change (freePiece m).symm ((Schreier.basis φ t root) (value FreeGroup.of (W c))).val=_
  change (freePiece m).symm ((Schreier.basis φ t root) (value FreeGroup.of (collapse φ t (orbitWord φ _ _)))).val=_
  have orders : orderOf (φ (value FreeGroup.of (words (g:=g) c.fst)))=orderOf (π (m.generators.boundary (index c.fst))) := by rw [deck,orderOf_inv]
  rw [hv,map_mul,map_mul,map_inv,map_pow,read,orders]

#print axioms covered_peripherals
end WellNestedWordProblem.SurfaceGraph.Rim
