import SurfaceMCFGCayley
import CenterGeometry

/-! Group operations and the universal property of the standard surface
presentation, in the group's native quotient of words. -/

namespace WellNestedWordProblem.SurfaceMCFG.Cayley
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Hom)
open MullerSchupp.PathGrowth
open MullerSchupp.GrammarDifferences (read)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] inv_product inv_invol inv_left inv_left'

def product (u v : Vertex g) : Vertex g := Quotient.liftOn₂ u v (fun a b => vertex (a++b))
  (fun _ _ _ _ x y => Quotient.sound (Presentation.mul x y))

private theorem back_equiv {a b : Word g} (p : Presentation g a b) : Presentation g (back a) (back b) := by
  have l := (Presentation.refl (back a)).mul (front_back b).symm
  have m := ((Presentation.refl (back a)).mul p.symm).mul (.refl (back b))
  have r := (back_front a).mul (.refl (back b))
  simp only [List.append_nil,List.nil_append] at l r
  rw [←List.append_assoc] at l
  exact l.trans (m.trans r)

def inverseVertex (u : Vertex g) : Vertex g := Quotient.liftOn u (fun w => vertex (back w))
  (fun _ _ p => Quotient.sound (back_equiv p))

instance vertexGroup : GroupLaw (Vertex g) where
  one := origin g
  mul := product
  inv := inverseVertex
  assoc x y z := Quotient.inductionOn₃ x y z (fun a b c => congrArg vertex (List.append_assoc a b c))
  one_mul x := Quotient.inductionOn x (fun _ => rfl)
  mul_one x := Quotient.inductionOn x (fun a => congrArg vertex (List.append_nil a))
  mul_inv x := Quotient.inductionOn x (fun a => Quotient.sound (front_back a))
  inv_mul x := Quotient.inductionOn x (fun a => Quotient.sound (back_front a))

@[simp] theorem vertex_empty : vertex (g := g) []=𝟙 := rfl
@[simp] theorem vertex_append (u v : Word g) : vertex (u++v)=vertex u ⋆ vertex v := rfl
@[simp] theorem vertex_back (w : Word g) : vertex (back w)=ι(vertex w) := rfl
theorem follow_mul (v : Vertex g) (w : Word g) : follow v w=v ⋆ vertex w :=
  Quotient.inductionOn v (fun _ => rfl)

def standard (i : Axis g) := vertex [generator i true]
def signedGen {G : Type} [GroupLaw G] (gens : Axis g→G) (s : Letter g) :=
  if forward s then gens (axis s) else ι(gens (axis s))

@[simp] theorem vertex_letter (s : Letter g) : vertex [s]=signedGen standard s := by
  rw [←generator_parts s]
  generalize axis s=i; generalize forward s=b
  cases b <;> simp [signedGen,standard]
  change vertex [generator i false]=vertex [inverse (generator i true)]
  simp

@[simp] theorem sing_gen {G : Type} [GroupLaw G] (gen : Axis g→G) (i : Axis g) (b : Bool) :
    signedGen gen (generator i b)=if b then gen i else ι(gen i) := by simp [signedGen]

theorem word_read (w : Word g) : vertex w=read (signedGen standard) w := by
  induction w with
  | nil => rfl
  | cons a l ih => change vertex ([a]++l)=_ ; rw [vertex_append,vertex_letter,ih]; rfl

private theorem signed_flip {G : Type} [GroupLaw G] (gen : Axis g→G) (s : Letter g) :
    signedGen gen (inverse s)=ι(signedGen gen s) := by
  rw [←generator_parts s]; generalize axis s=i; generalize forward s=b
  cases b <;> simp

def presentedHom {G : Type} [GroupLaw G] (gen : Axis g→G)
    (relation : read (signedGen gen) (relator g)=𝟙) : Hom (Vertex g) G where
  map := fun v => Quotient.liftOn v (read (signedGen gen)) (by
    intro a b (h : Presentation g a b)
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
    | mul _ _ ih jh => simp [ih,jh]
    | cancel a => simp [MullerSchupp.GrammarDifferences.read,signed_flip]
    | face => exact relation)
  unit := rfl
  mult x y := Quotient.inductionOn₂ x y (fun a b => MullerSchupp.GrammarDifferences.read_append _ a b)

@[simp] theorem presented_on_word {G : Type} [GroupLaw G] (gen : Axis g→G) (rel) (w : Word g) :
    (presentedHom gen rel).map (vertex w)=read (signedGen gen) w := rfl

@[simp] theorem presented_on_standard {G : Type} [GroupLaw G] (gen : Axis g→G) (rel) (i : Axis g) :
    (presentedHom gen rel).map (standard i)=gen i := by
  change read (signedGen gen) [generator i true]=_
  simp [MullerSchupp.GrammarDifferences.read]

def comm {G : Type} [GroupLaw G] (a b : G) := a ⋆ b ⋆ ι a ⋆ ι b

theorem read_handle {G : Type} [GroupLaw G] (gen : Axis g→G) (i : Fin g) :
    read (signedGen gen) (handle i)=comm (gen (.inl i)) (gen (.inr i)) := by
  simp [MullerSchupp.GrammarDifferences.read,handle,signedGen,axis,forward,comm,GroupLaw.assoc]

theorem vertex_handle (i : Fin g) : vertex (handle i)=comm (standard (.inl i)) (standard (.inr i)) :=
  (word_read _).trans (read_handle ..)

@[simp] theorem relator_one (g : Nat) : vertex (relator g)=(𝟙 : Vertex g) := Quotient.sound (Presentation.face)

end WellNestedWordProblem.SurfaceMCFG.Cayley
