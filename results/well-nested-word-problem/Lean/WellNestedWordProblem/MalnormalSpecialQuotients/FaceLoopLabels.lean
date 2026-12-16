import WellNestedWordProblem.MalnormalSpecialQuotients.SubdividedSquarePaths
import WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentReadings

/-! All labels of loops in the original double-dot cover occur
as labels of based face paths. Conversely each face path expands
to an original path with the prescribed endpoints. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory
variable {L V:Type} {E:L→L→Prop} {X:Local E V}
local instance instDecidableEqHyperplane_wNMSQTFaceLoopLabels : DecidableEq (Hyperplane X):=Classical.decEq _

def wordFunctor : FreeGroupoid (Cube X)⥤SingleObj (Artin E):=FreeGroupoid.lift reading
def word {x y:FreeGroupoid (Cube X)} (p:x⟶y):Artin E:=wordFunctor.map p

theorem word_face {A B:Cube X} (h:Face A B) : word (incidence h)=B.product (offset h) (offset_sub h):=FreeGroupoid.lift_map_homMk reading (homOfLE h)

@[simp] theorem word_comp {x y z:FreeGroupoid (Cube X)} (p:x⟶y) (q:y⟶z) : word (p≫q)=word q*word p:=wordFunctor.map_comp p q

@[simp] theorem word_inv {x y:FreeGroupoid (Cube X)} (p:x⟶y) : word (Groupoid.inv p)=(word p)⁻¹:=Attachments.read_inv wordFunctor p

theorem word_edge {a:L} {p q:Sheets X} (e:(cover X).edge a p q) : word (traverse e)=(gen E a)⁻¹ := by
  have lo:offset (initial_face e)=∅:=unique_offset _ ((vertex_corner p).trans (line_start e).symm)
  have hi:offset (final_face e)={axisOf e}:=unique_offset _ ((vertex_corner q).trans (line_end e).symm)
  rw [traverse,word_comp,word_inv,word_face,word_face]
  have x:(line e).product (offset (initial_face e)) (offset_sub (initial_face e))=1:=by simp only [lo,product_empty]
  have y:(line e).product (offset (final_face e)) (offset_sub (final_face e))=gen E a:=by
    simp only [hi,product]; exact Finset.noncommProd_singleton ..
  rw [x,y,mul_one]

theorem realized {x y:FreeGroupoid (Cube X)} (p:x⟶y) :
    Path (cover X) (y.as.as.corner ∅) (word p) (x.as.as.corner ∅) := by
  induction p using FreeGroupoid.hom_rec with
  | @homMk x y f=>
    rw [show word (FreeGroupoid.homMk f)=reading.map f from FreeGroupoid.lift_map_homMk reading f]
    exact on_face (leOfHom f)
  | comp f g p q=>rw [word_comp]; exact q.append p
  | inv f p=>
    rw [←Groupoid.inv_eq_inv,word_inv]
    exact p.reverse

theorem all_labels {x y:Sheets X} {g:Artin E} (p:Path (cover X) x g y) :
    ∃f:Foot y⟶Foot x,word f=g := by
  induction p with
  | nil=>exact ⟨𝟙 _,wordFunctor.map_id _⟩
  | plus a _ e ih=>
    obtain ⟨f,h⟩:=ih
    exact ⟨Groupoid.inv (traverse e)≫f,by rw [word_comp,h,word_inv,word_edge,inv_inv]⟩
  | minus a _ e ih=>
    obtain ⟨f,h⟩:=ih
    exact ⟨traverse e≫f,by rw [word_comp,h,word_edge]⟩

def labelMap (x:Sheets X):End (Foot x)→*loops (cover X) x :=
  (Frames.atBase wordFunctor (Foot x)).codRestrict _ (fun p=>by
    have h:=realized p
    change Path (cover X) ((vertex x).corner ∅) (word p) ((vertex x).corner ∅) at h
    change Path (cover X) x (word p) x
    simpa only [vertex_corner] using h)

theorem labelMap_surjective (x:Sheets X):Function.Surjective (labelMap x):=by
  intro g
  obtain ⟨f,h⟩:=all_labels g.property
  exact ⟨f,Subtype.ext h⟩

#print axioms labelMap_surjective
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

