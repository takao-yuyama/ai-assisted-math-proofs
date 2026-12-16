import WellNestedWordProblem.MalnormalSpecialQuotients.SubdividedSquarePaths
import WellNestedWordProblem.MalnormalSpecialQuotients.SquarePathGroups
import WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentReadings

/-! Any group-valued edge-path invariant of the subdivided cubical
face complex evaluates words in the square presentation of its
original cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory
variable {L V K:Type} [Group K] {E:L→L→Prop} {X:Local E V}
local instance instDecidableEqHyperplane_wNMSQTFaceWordRecovery : DecidableEq (Hyperplane X):=Classical.decEq _
variable (sy:∀a b,E a b→E b a) (ir:∀a,¬E a a) (T:FreeGroupoid (Cube X)⥤SingleObj K)

def letterImage (v:Original (cover X)) : K:=(show K from T.map (traverse v.property))⁻¹

theorem map_signed (s:Bool) (a:L) {x y:Sheets X} (e:step (cover X) s a x y) :
    FreeGroup.lift (letterImage T) (SquarePaths.directed (cover X) s a x y e)=(show K from T.map (signed s a e))⁻¹ := by
  cases s with
  | true=>exact FreeGroup.lift_apply_of ..
  | false=>change FreeGroup.lift (letterImage T) ((FreeGroup.of ⟨(a,y,x),e⟩)⁻¹)=(show K from T.map (Groupoid.inv (traverse e)))⁻¹
           rw [map_inv,FreeGroup.lift_apply_of,Attachments.read_inv]; rfl

include sy ir in
def evaluate : SquarePaths.EdgeGroup (cover X)→*K:=PresentedGroup.toGroup (f:=letterImage T) (by
  rintro _ ⟨a,b,comm,s,t,x,y,z,w,xy,xz,yw,zw,rfl⟩
  have apart:a≠b:=fun eq=>ir b (eq ▸ comm)
  have eq:=congrArg T.map (signed_square comm (sy a b comm) apart s t xy xz yw zw)
  rw [T.map_comp,T.map_comp] at eq
  have prod_:(T.map (signed t b yw):K)*T.map (signed s a xy)=T.map (signed s a zw)*T.map (signed t b xz):=eq
  rw [map_mul,map_inv,map_mul,map_mul,map_signed,map_signed,map_signed,map_signed]
  have pair: (show K from T.map (signed s a xy))⁻¹*(show K from T.map (signed t b yw))⁻¹=
      (show K from T.map (signed t b xz))⁻¹*(show K from T.map (signed s a zw))⁻¹:=by
    simpa only [mul_inv_rev] using congrArg Inv.inv prod_
  rw [pair,mul_inv_cancel])

theorem evaluate_edge {a:L} {x y:Sheets X} (e:(cover X).edge a x y) :
    evaluate sy ir T (SquarePaths.letter (cover X) true a x y e)=(show K from T.map (traverse e))⁻¹:=
  PresentedGroup.toGroup.of ..

def toCube (C:Cube X) (s:Finset (Hyperplane X)) (hs:s⊆C.axes):Foot (C.corner s)⟶FreeGroupoid.mk C :=
  incidence (C.vertex_face hs)

theorem edge_to_cube (C:Cube X) {s} (hs:s⊆C.axes) {h:Hyperplane X} (ha:h∈C.axes) (off:h∉s):
    traverse (C.edge hs ha off)=C.toCube s hs ≫ Groupoid.inv (C.toCube (insert h s) (Finset.insert_subset ha hs)) := by
  let e:=C.edge hs ha off
  have wall_:axisOf e=h:=(C.edges s hs h ha off).choose_spec
  have f:=line_face e C s hs h ha off wall_ rfl rfl
  exact via e f

theorem tracked_cube (C:Cube X) (s:Finset (Hyperplane X)) (hs:s⊆C.axes) :
    ∃w:SquarePaths.EdgeGroup (cover X),
      Path (SquarePaths.universal (cover X)) (C.corner ∅,1) (C.product s hs) (C.corner s,w) ∧
      evaluate sy ir T w=(show K from T.map (C.toCube ∅ (Finset.empty_subset _)))⁻¹*T.map (C.toCube s hs) := by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨1,by simpa using (Path.nil (C.corner ∅,1)),by rw [map_one,inv_mul_cancel]⟩
  | @insert h s off ih=>
    let sub:=Finset.Subset.trans (Finset.subset_insert h s) hs
    let ha:=hs (Finset.mem_insert_self h s)
    let e:=C.edge sub ha off
    obtain ⟨w,p,hp⟩:=ih sub
    let k:=SquarePaths.letter (cover X) true (color X h) _ _ e
    have eq:C.product (insert h s) hs=C.product s sub*axis h:=Finset.noncommProd_insert_of_notMem' _ _ _ _ off
    refine ⟨w*k,?_,?_⟩
    · rw [eq]; exact p.plus (color X h) ⟨e,rfl⟩
    · rw [map_mul,hp,show evaluate sy ir T k=(show K from T.map (traverse e))⁻¹ from evaluate_edge sy ir T e]
      rw [edge_to_cube C sub ha off,T.map_comp]
      change _ * (T.map (Groupoid.inv (C.toCube (insert h s) hs)) * (show K from T.map (C.toCube s sub)))⁻¹=_
      rw [Attachments.read_inv]; group

#print axioms tracked_cube
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

