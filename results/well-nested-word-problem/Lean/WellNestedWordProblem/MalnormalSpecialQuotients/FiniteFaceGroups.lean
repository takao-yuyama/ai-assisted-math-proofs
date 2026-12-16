import WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentReadings
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Fintype.Sigma

/-! Finite face data give finitely generated based groups even if
the completed path groupoid has infinitely many arrows. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Frames
open CategoryTheory
variable {C:Type} [Category.{0} C]
instance instFiniteFreeGroupoid_wNMSQTFiniteFaceGroups [Finite C] : Finite (FreeGroupoid C) :=
  Finite.of_surjective _ (FreeGroupoid.of_obj_bijective (C:=C)).2

theorem finite_presentation_generators [Finite C] [∀x y:C,Finite (x⟶y)] (o:FreeGroupoid C) : Group.FG (End o) := by
  let _ : Fintype C:=Fintype.ofFinite C
  let _ (x y:C):Fintype (x⟶y):=Fintype.ofFinite _
  let labels:(Σx:C,Σy:C,x⟶y)→End o:=fun a=>value o (FreeGroupoid.homMk a.2.2)
  let H:=Subgroup.closure (Set.range labels)
  have every {x y:FreeGroupoid C} (p:x⟶y) : value o p∈H := by
    induction p using FreeGroupoid.hom_rec with
    | @homMk x y f=>exact Subgroup.subset_closure ⟨⟨x,y,f⟩,rfl⟩
    | comp f g ih jh=>rw [value_comp]; exact H.mul_mem jh ih
    | inv f ih=>
      have cancel:value o (inv f)*value o f=1:=by
        rw [←value_comp,IsIso.hom_inv_id]
        exact (transport o).map_id _
      exact (eq_inv_of_mul_eq_one_left cancel).symm ▸ H.inv_mem ih
  apply Group.fg_iff.mpr
  refine ⟨Set.range labels,top_unique (fun g _=>?_),Set.finite_range _⟩
  exact value_loop o g ▸ every g

#print axioms finite_presentation_generators
end WellNestedWordProblem.MalnormalSpecialQuotients.Frames

