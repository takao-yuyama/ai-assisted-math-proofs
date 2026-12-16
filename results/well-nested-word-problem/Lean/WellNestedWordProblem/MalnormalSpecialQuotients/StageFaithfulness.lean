import Mathlib.Combinatorics.Quiver.ReflQuiver
import WellNestedWordProblem.MalnormalSpecialQuotients.BinaryFaceComponents
import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalCarrierArrangement

/-! The actual based group of a selected double-dot stage embeds
when its individual monochromatic lifts are simply connected,
their attaching arrows are connected, and their physical carrier
labels give an injective map to the geometric incidence forest. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
variable {L V I:Type} {E:L→L→Prop} {X:Local E V} (Z:I→Peripheral X)
variable {D:Finset (Hyperplane X)} {t:Mask X}

theorem stage_faithful {T A B:Type} {O:Distance T} {C Q M:Nat} (d:Arrangement O A B C Q M)
    (geo:Geodesic O) (hyp:Rips.FourPoint O C)
    (P:Stage Z D t→Prop) (o:FreeGroupoid (Stage Z D t))
    (b:Components (fun y=>¬liftedRed Z P o y)→A) (r:Components (liftedRed Z P o)→B)
    (ib:Function.Injective b) (ir:Function.Injective r)
    (simple:∀j,SimplePart (fiber (classify (liftedRed Z P o)) j))
    (connected:∀a c,∀e f:Dart (classify (liftedRed Z P o)) a c,
      Relation.EqvGen (fun u v:Dart (classify (liftedRed Z P o)) a c=>u≤v) e f)
    (located:∀a c,Dart (classify (liftedRed Z P o)) a c→meet (d.black (b a)) (d.red (r c)))
    (x:FreeGroupoid {x//P x}) (route:o⟶(ChamberGluing.fromPart P).obj x):
    Function.Injective ((ChamberGluing.fromPart P).mapEnd x):=by
  let red:=liftedRed Z P o
  let f:graph (classify red)→g carrierGraph d:={
    toFun:=Sum.map b r
    map_rel':=by
      rintro (a|c) (a'|c') e
      · exact e.elim
      · exact located a c' e.some
      · exact located a' c e.some
      · exact e.elim }
  have inject:Function.Injective f:=by
    rintro (u|u) (v|v) e
    · exact congrArg Sum.inl (ib (Sum.inl.inj e))
    · cases e
    · cases e
    · exact congrArg Sum.inr (ir (Sum.inr.inj e))
  have forest:=SimpleGraph.IsAcyclic.comap f inject (incidence_forest d geo hyp)
  apply faithful_at P o x route
  exact simple_faces (classify red) (kind_up red (lifted_up Z P o)) connected forest (component_connected red) simple _

#print axioms stage_faithful
end WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
