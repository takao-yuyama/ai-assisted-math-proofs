import WNPlaneIndexEvaluation

/-! Conjugation on the universal free product, including its effect on
each cyclic and character factor. Joint faithfulness gives the action
laws on the entire group. -/
namespace WNPlane.EvaluationProduct
open Monoid.CoprodI VirtualCentralizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I T:Type} [Group F] [Group G]

def allEv (A:Axes.System G) (f:I→F→*G) : Formal A f→*(F→G) where
  toFun w x := Ev A f x w
  map_one' := funext (fun _ => map_one _)
  map_mul' u v := funext (fun _ => map_mul _ u v)

theorem allEv_injective [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (A:Axes.System G) (f:I→F→*G) (prep:Adapted A f) :
    Function.Injective (allEv A f) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w unit
  exact jointly_faithful tf m wp (ofFamily A f prep) w (fun x => congrFun unit x)

noncomputable def shiftAxis (A:Axes.System G) (c:G) (d:A.Dir) : A.Dir := Classical.choose (A.transport c d)

noncomputable def orientation (A:Axes.System G) (c:G) (d:A.Dir) : Character F→*Character F := by
  classical
  exact if Axes.push c (A.axis d)=A.axis (shiftAxis A c d) then MonoidHom.id _ else
    {toFun := Inv.inv, map_one' := inv_one, map_mul' := fun x y => by simp [mul_comm]}

noncomputable def sendLetter (A:Axes.System G) (f:I→F→*G) (c:G) :
    (s:Moving f⊕A.Dir)→Factor F s→*Formal A f
  | .inl g => of (M:=Factor F) (i:=(.inl (moveMap c g) : Moving f⊕A.Dir))
  | .inr d => (of (M:=Factor F) (i:=(.inr (shiftAxis A c d) : Moving f⊕A.Dir))).comp (orientation A c d)

noncomputable def translate (A:Axes.System G) (f:I→F→*G) (c:G) : Formal A f→*Formal A f :=
  lift (sendLetter A f c)

theorem translate_eval (A:Axes.System G) (f:I→F→*G) (c:G) (w:Formal A f) (x:F) :
    Ev A f x (translate A f c w)=c*Ev A f x w*c⁻¹ := by
  classical
  have eq : (Ev A f x).comp (translate A f c)=(MulAut.conj c).toMonoidHom.comp (Ev A f x) := by
    apply ext_hom
    intro idx
    apply MonoidHom.ext
    intro q
    cases idx with
    | inl g =>
      simp only [MonoidHom.comp_apply,Ev,evaluate,translate,lift_of,sendLetter,evaluateLetter]
      change (MulAut.conj c (g.val x))^q.toAdd=MulAut.conj c ((g.val x)^q.toAdd)
      exact (map_zpow _ _ _).symm
    | inr d =>
      simp only [MonoidHom.comp_apply,Ev,evaluate,translate,lift_of,sendLetter,evaluateLetter]
      change (A.axis (shiftAxis A c d))^((orientation A c d q x).toAdd)=MulAut.conj c ((A.axis d)^(q x).toAdd)
      rw [map_zpow]
      by_cases keep : Axes.push c (A.axis d)=A.axis (shiftAxis A c d)
      · change _=(Axes.push c (A.axis d))^(q x).toAdd
        rw [keep]; simp [orientation,keep]
      · have inv := (Classical.choose_spec (A.transport c d)).resolve_left keep
        change _=(Axes.push c (A.axis d))^(q x).toAdd
        change Axes.push c (A.axis d)=(A.axis (shiftAxis A c d))⁻¹ at inv
        rw [inv]; simp only [orientation,if_neg keep]
        change (A.axis (shiftAxis A c d))^(-(q x).toAdd)=(A.axis (shiftAxis A c d))⁻¹^(q x).toAdd
        simp
  exact DFunLike.congr_fun eq w

theorem translate_eq {A:Axes.System G} {f:I→F→*G} (inj:Function.Injective (allEv A f)) (c b:G) (w:Formal A f) :
    translate A f (c*b) w=translate A f c (translate A f b w) := by
  apply inj
  funext x; change Ev A f x _=Ev A f x _
  simp [translate_eval,mul_assoc]

theorem translate_one {A:Axes.System G} {f:I→F→*G} (inj:Function.Injective (allEv A f)) (w:Formal A f) :
    translate A f 1 w=w := by
  apply inj
  funext x; change Ev A f x _=Ev A f x _
  simp [translate_eval]

noncomputable def action {A:Axes.System G} {f:I→F→*G} (inj:Function.Injective (allEv A f)) : G→*MulAut (Formal A f) where
  toFun c := {
    toFun := translate A f c
    invFun := translate A f c⁻¹
    left_inv := fun w => by rw [←translate_eq inj,inv_mul_cancel,translate_one inj]
    right_inv := fun w => by rw [←translate_eq inj,mul_inv_cancel,translate_one inj]
    map_mul' := map_mul _ }
  map_one' := by ext w; exact translate_one inj w
  map_mul' c b := by ext w; exact translate_eq inj c b w

#print axioms allEv_injective
#print axioms action
end WNPlane.EvaluationProduct
