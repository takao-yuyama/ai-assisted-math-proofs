import WNGraphPairFreeSplitting
import Mathlib.GroupTheory.PushoutI

namespace WellNestedWordProblem.GraphPair.PeripheralAmalgam
open Monoid
variable {A:Type} [Group A] (C:Subgroup A) (B:Type) [Group B]

abbrev Vertex : Bool→Type
  | true => A
  | false => Coprod C B

instance vertexGroup (b:Bool) : Group (Vertex C B b) := by cases b <;> unfold Vertex <;> infer_instance

def attach : (b:Bool)→C→*Vertex C B b
  | true => C.subtype
  | false => Coprod.inl

abbrev Amalgam := PushoutI (attach C B)
def toFactor : (b:Bool)→Vertex C B b→*Coprod A B
  | true => Coprod.inl
  | false => Coprod.lift (Coprod.inl.comp C.subtype) Coprod.inr

def toFree : Amalgam C B→*Coprod A B := PushoutI.lift (toFactor C B) (Coprod.inl.comp C.subtype) (by
  intro b; cases b <;> rfl)

def fromFree : Coprod A B→*Amalgam C B := Coprod.lift (PushoutI.of (φ:=attach C B) true) ((PushoutI.of (φ:=attach C B) false).comp Coprod.inr)

private theorem left_left (x:A) : toFree C B (fromFree C B (Coprod.inl x))=Coprod.inl x := by
  change toFree C B (PushoutI.of (φ:=attach C B) true x)=_
  exact PushoutI.lift_of .. 
private theorem left_right (x:B) : toFree C B (fromFree C B (Coprod.inr x))=Coprod.inr x := by
  change toFree C B (PushoutI.of (φ:=attach C B) false (Coprod.inr x))=_
  rw [toFree,PushoutI.lift_of]; rfl

theorem on_peripheral (x:C) :
    (PushoutI.of (φ:=attach C B) true (x:A):Amalgam C B)=PushoutI.of (φ:=attach C B) false (Coprod.inl x) :=
  (PushoutI.of_apply_eq_base (attach C B) true x).trans (PushoutI.of_apply_eq_base (attach C B) false x).symm

/-- A * (C * B) amalgamated over C is precisely A * B, with the
displayed copies of A, B, and C * B. This is a cyclic splitting when
C is cyclic and both attaching images are proper. -/
def regroup : Coprod A B≃*Amalgam C B where
  toFun := fromFree C B
  invFun := toFree C B
  left_inv := by
    suffices eq:(toFree C B).comp (fromFree C B)=MonoidHom.id _ from DFunLike.congr_fun eq
    exact Coprod.hom_ext (MonoidHom.ext (left_left C B)) (MonoidHom.ext (left_right C B))
  right_inv := by
    suffices eq:(fromFree C B).comp (toFree C B)=MonoidHom.id _ from DFunLike.congr_fun eq
    apply PushoutI.hom_ext_nonempty
    intro b
    cases b with
    | true =>
      apply MonoidHom.ext
      intro x
      change fromFree C B (toFree C B (PushoutI.of (φ:=attach C B) true x))=_
      rw [toFree,PushoutI.lift_of]; rfl
    | false =>
      apply Coprod.hom_ext <;> apply MonoidHom.ext
      · intro x
        change fromFree C B (toFree C B (PushoutI.of (φ:=attach C B) false (Coprod.inl x)))=_
        rw [toFree,PushoutI.lift_of]
        exact on_peripheral C B x
      · intro x
        change fromFree C B (toFree C B (PushoutI.of (φ:=attach C B) false (Coprod.inr x)))=_
        rw [toFree,PushoutI.lift_of]; rfl
  map_mul' := map_mul _

theorem attach_injective (b:Bool) : Function.Injective (attach C B b) := by
  cases b
  · exact Coprod.inl_injective
  · exact Subtype.val_injective

theorem proper [Nontrivial B] (strict:C≠⊤) (b:Bool) : ¬Function.Surjective (attach C B b) := by
  cases b with
  | true => intro h; exact strict (eq_top_iff.mpr (fun z _=>by obtain ⟨c,rfl⟩:=h z; exact c.property))
  | false =>
    intro h
    obtain ⟨x,hx⟩:=exists_ne (1:B)
    obtain ⟨c,eq⟩:=h (Coprod.inr x)
    have val:=congrArg (Coprod.snd:Coprod C B→*B) eq
    exact hx (val.symm.trans (Coprod.snd_apply_inl (N:=B) c))

end WellNestedWordProblem.GraphPair.PeripheralAmalgam
#print axioms WellNestedWordProblem.GraphPair.PeripheralAmalgam.regroup
