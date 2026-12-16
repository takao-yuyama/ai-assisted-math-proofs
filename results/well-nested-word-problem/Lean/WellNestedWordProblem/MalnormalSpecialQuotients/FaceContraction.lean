import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.CategoryTheory.Category.Preorder

/-! An order-preserving contraction onto fixed faces induces an
equivalence of edge-path groupoids. This applies to the barycentric
chamber complexes without deleting any peripheral path classes. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths
open CategoryTheory
noncomputable section
variable {C D:Type} [Preorder C] [Preorder D]

def orderedIso (F G:C⥤D) (below:∀c,F.obj c≤G.obj c) : FreeGroupoid.map F≅FreeGroupoid.map G := by
  apply FreeGroupoid.liftNatIso
  refine NatIso.ofComponents (F:=FreeGroupoid.of C ⋙ FreeGroupoid.map F) (G:=FreeGroupoid.of C ⋙ FreeGroupoid.map G)
    (fun c=>(Groupoid.isoEquivHom (C:=FreeGroupoid D) (X:=FreeGroupoid.mk (F.obj c)) (Y:=FreeGroupoid.mk (G.obj c))).symm
      (FreeGroupoid.homMk (C:=D) (homOfLE (below c)))) ?_
  intro x y f
  change (FreeGroupoid.of D).map (F.map f) ≫ (FreeGroupoid.of D).map (homOfLE (below y))=
    (FreeGroupoid.of D).map (homOfLE (below x)) ≫ (FreeGroupoid.of D).map (G.map f)
  rw [←Functor.map_comp,←Functor.map_comp]
  exact congrArg (FreeGroupoid.of D).map (Subsingleton.elim ..)

def twoMaps (R:C⥤D) (I:D⥤C) (left:∀c,I.obj (R.obj c)≤c) (right:∀d,R.obj (I.obj d)≤d) :
    FreeGroupoid C ≌ FreeGroupoid D := by
  apply CategoryTheory.Equivalence.mk (FreeGroupoid.map R) (FreeGroupoid.map I)
  · rw [←FreeGroupoid.map_comp,←FreeGroupoid.map_id]
    exact (orderedIso (R⋙I) (𝟭 _) left).symm
  · rw [←FreeGroupoid.map_comp,←FreeGroupoid.map_id]
    exact orderedIso (I⋙R) (𝟭 _) right

variable (r:C→C) (mon:Monotone r) (below:∀c,r c≤c) (fixed:∀c,r (r c)=r c)
abbrev Fixed := {c:C // r c=c}

def retract : C⥤Fixed r := (show Monotone (fun c:C=>(⟨r c,fixed c⟩:Fixed r)) from fun _ _ h=>mon h).functor
def inclusion : Fixed r⥤C:= (show Monotone (fun c:Fixed r=>c.val) from fun _ _ h=>h).functor

def equivalence : FreeGroupoid C ≌ FreeGroupoid (Fixed r) := by
  let R:=retract r mon fixed
  let I:=inclusion r
  exact twoMaps R I below (fun c=>show r c.val≤c.val from below _)

#print axioms equivalence
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths

