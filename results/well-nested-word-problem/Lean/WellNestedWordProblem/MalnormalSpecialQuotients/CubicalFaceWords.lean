import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRelativeStages
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiniteChambers
import Mathlib.Data.Finset.NoncommProd

/-! Moving a corner through a cube reads the product of exactly
the directions that change. Because those directions commute,
this reads all arrows of the face complex and their compositions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory
variable {L V:Type} {E:L→L→Prop} {X:Local E V}
local instance instDecidableEqHyperplane_wNMSQTCubicalFaceWords : DecidableEq (Hyperplane X):=Classical.decEq _

def axis (h:Hyperplane X):Artin E:=gen E (color X h)
def product (C:Cube X) (s:Finset (Hyperplane X)) (hs:s⊆C.axes) : Artin E:=
  s.noncommProd axis (fun a ha b hb ne=>gen_commute (C.comm a (hs ha) b (hs hb) ne))

@[simp] theorem product_empty (C:Cube X):C.product ∅ (Finset.empty_subset _)=1:=rfl
theorem in_cube (C:Cube X) (s:Finset (Hyperplane X)) (hs:s⊆C.axes) :
    Path (cover X) (C.corner ∅) (C.product s hs) (C.corner s) := by
  induction s using Finset.induction_on with
  | empty=>simpa using (Path.nil (C.corner ∅))
  | @insert a s off ih=>
    have sub:=Finset.Subset.trans (Finset.subset_insert a s) hs
    have h:=C.edge sub (hs (Finset.mem_insert_self a s)) off
    have path:= (ih sub).plus (color X a) h
    have eq:C.product (insert a s) hs=C.product s sub*axis a:=Finset.noncommProd_insert_of_notMem' _ _ _ _ off
    rw [eq]; exact path

def offset {C D:Cube X} (face:Face C D):Finset (Hyperplane X):=face.choose
theorem offset_sub {C D:Cube X} (face:Face C D): offset face⊆D.axes :=face.choose_spec.1

theorem corner_offset {C D:Cube X} (face:Face C D):C.corner ∅=D.corner (offset face):=by
  simpa [offset] using face.choose_spec.2.2.2 ∅ (Finset.empty_subset _)

theorem unique_offset {C D:Cube X} (face:Face C D) {u} (h:C.corner ∅=D.corner u) : offset face=u :=
  D.sheet_injective (congrArg Prod.snd ((corner_offset face).symm.trans h))

theorem offset_trans {A B C:Cube X} (f:Face A B) (g:Face B C) :
    offset (f.trans g)=offset g ∪ offset f :=
  unique_offset _ ((corner_offset f).trans (g.choose_spec.2.2.2 (offset f) (offset_sub f)))

def reading : Cube X⥤SingleObj (Artin E) where
  obj _:=SingleObj.star _
  map {C D} f:=D.product (offset (leOfHom f)) (offset_sub _)
  map_id C:=by
    have eq:offset (Face.refl C)=∅:=unique_offset _ rfl
    change C.product (offset (Face.refl C)) _=1
    simp only [eq,product_empty]
  map_comp {A B C} f g:=by
    let p:Face A B:=leOfHom f
    let q:Face B C:=leOfHom g
    change C.product (offset (p.trans q)) _=C.product (offset q) _*B.product (offset p) _
    have sub:offset q∪offset p⊆C.axes:=Finset.union_subset (offset_sub q) ((offset_sub p).trans q.choose_spec.2.2.1)
    have eq:C.product (offset (p.trans q)) (offset_sub _) = C.product (offset q∪offset p) sub:=
      Finset.noncommProd_congr (offset_trans p q) (fun _ _=>rfl) _
    exact eq.trans (Finset.noncommProd_union_of_disjoint (q.choose_spec.2.1.mono_right (offset_sub p)) _ _)

theorem on_face {A B:Cube X} (f:Face A B) :
    Path (cover X) (B.corner ∅) (reading.map (homOfLE f)) (A.corner ∅) :=
  (corner_offset f).symm ▸ B.in_cube (offset f) (offset_sub f)

#print axioms reading
#print axioms on_face
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

