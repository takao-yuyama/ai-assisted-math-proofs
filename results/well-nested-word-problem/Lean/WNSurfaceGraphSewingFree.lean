import WNSurfaceGraphSewingCoordinates
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Spanning
variable {I E P N H:Type} {X:I→Type} [Group P] [Group N] [Group H] {D:Datum X E} {van:E→Prop}

structure Represents (D:Datum X E) (van:E→Prop) (P:Type) [Group P] where
  gen : Values D van P
  lift : ∀{L:Type} [Group L] (d:Values D van L),∃!f:P→*L,gen.post f=d

noncomputable def extend (m:Represents D van P) (d:Values D van H) := (m.lift d).choose
theorem extension (m:Represents D van P) (d:Values D van H) : m.gen.post (extend m d)=d := (m.lift d).choose_spec.1
theorem post_inj (m:Represents D van P) {f g:P→*H} (h:m.gen.post f=m.gen.post g) : f=g :=
  ((m.lift (m.gen.post g)).choose_spec.2 f h).trans ((m.lift (m.gen.post g)).choose_spec.2 g rfl).symm

theorem post_comp (d:Values D van P) (f:P→*N) (g:N→*H) : d.post (g.comp f)=(d.post f).post g := rfl

variable (m:Represents D (fun _=>False) P) (n:Represents D (inTree D.tree) N)
noncomputable def inclusion : N→*P := extend n (norm m.gen)
noncomputable def coord (v:Side D) : P := gauge D.tree m.gen.seam v.val

theorem based_part (f:P→*H) : n.gen.post (f.comp (inclusion m n))=norm (m.gen.post f) := by
  rw [post_comp,inclusion,extension,norm_post]

theorem side_part (f:P→*H) (v:Side D) : f (coord m v)=gauge D.tree (m.gen.post f).seam v.val :=
  (gauge_map D.tree m.gen.seam f v.val).symm

theorem full_part (f g:P→*H) (core:f.comp (inclusion m n)=g.comp (inclusion m n))
    (frame:∀v,f (coord m v)=g (coord m v)) : f=g := by
  apply post_inj m
  have base : norm (m.gen.post f)=norm (m.gen.post g) := by rw [←based_part m n,←based_part m n,core]
  have side : (fun v:Side D=>gauge D.tree (m.gen.post f).seam v.val)=(fun v:Side D=>gauge D.tree (m.gen.post g).seam v.val) :=
    funext (fun v=>(side_part m f v).symm.trans ((frame v).trans (side_part m g v)))
  exact (full_norm _).symm.trans ((congrArg₂ full base side).trans (full_norm _))

include m n in
/-- Retaining the letters of the spanning tree adds freely independent
vertex coordinates. Therefore freeness of the based group would imply
freeness of the full edge presentation. -/
theorem full_free [IsFreeGroup N] : IsFreeGroup P := by
  let letters := Sum.elim (inclusion m n∘IsFreeGroup.of) (coord m)
  apply IsFreeGroup.ofUniqueLift (IsFreeGroup.Generators N ⊕ Side D) letters
  intro L _ a
  let χ:N→*L := IsFreeGroup.lift (a∘Sum.inl)
  let marks:Side D→L := a∘Sum.inr
  let f:=extend m (full (n.gen.post χ) marks)
  have core : f.comp (inclusion m n)=χ := by
    apply post_inj n
    rw [based_part,show m.gen.post f=full (n.gen.post χ) marks from extension ..,norm_full]
  have frame (v:Side D) : f (coord m v)=marks v := by
    rw [side_part,show m.gen.post f=full (n.gen.post χ) marks from extension ..,full_gauge]
    simp [sectionAt,v.property]
  have on (b:IsFreeGroup.Generators N ⊕ Side D) : f (letters b)=a b := by
    cases b with
    | inl i =>
      change (f.comp (inclusion m n)) (IsFreeGroup.of i)=_
      rw [core]; exact congrFun (IsFreeGroup.lift.symm_apply_apply (a∘Sum.inl)) i
    | inr v=>exact frame v
  refine ⟨f,on,?_⟩
  intro h same
  apply full_part m n
  · apply IsFreeGroup.ext_hom
    intro i; exact (same (.inl i)).trans (on (.inl i)).symm
  · intro v; exact (same (.inr v)).trans (on (.inr v)).symm

#print axioms full_free
end WellNestedWordProblem.SurfaceGraph.Sewing
