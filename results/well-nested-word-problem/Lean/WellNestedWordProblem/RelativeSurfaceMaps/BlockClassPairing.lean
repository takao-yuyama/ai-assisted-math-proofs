import WellNestedWordProblem.RelativeSurfaceMaps.BlockPeripheralGraph

/-! The two partitions of the darts match under reversal. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon

variable {I E U : Type} {w : Multiword I E} (B : U → VertexBlock w)

def LocalClass (u : U) : Bool → Type
  | true => (B u).Open
  | false => (B u).Closed

def localClass (u : U) : (b : Bool) → (B u).Dart → LocalClass B u b
  | true => (B u).openClass
  | false => (B u).closedClass

abbrev DartClasses (b : Bool) := Σ u, LocalClass B u b

/-- An open or closed class of a dart retains the block which contains it. -/
def dartClass (b : Bool) (d : RawDarts B) : DartClasses B b :=
  ⟨d.1,localClass B d.1 b d.2⟩

theorem dartClass_surjective (b : Bool) : Function.Surjective (dartClass B b) := by
  rintro ⟨u,c⟩
  have onto : Function.Surjective (localClass B u b) := by
    cases b
    · exact (B u).closed_onto
    · exact (B u).open_onto
  obtain ⟨a,rfl⟩ := onto c
  exact ⟨⟨u,a⟩,rfl⟩

theorem dartClass_sameBlock {u : U} (b : Bool) (a d : (B u).Dart) :
    dartClass B b ⟨u,a⟩ = dartClass B b ⟨u,d⟩ ↔ localClass B u b a = localClass B u b d := by
  change (⟨u,localClass B u b a⟩ : DartClasses B b) = ⟨u,localClass B u b d⟩ ↔ _
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2,
    fun h => Sigma.mk.inj_iff.mpr ⟨rfl,heq_of_eq h⟩⟩

theorem physicalLabel_of_class_eq {b : Bool} {a d : RawDarts B}
    (same : dartClass B b a = dartClass B b d) : physicalLabel B a = physicalLabel B d := by
  rcases a with ⟨u,a⟩
  rcases d with ⟨v,d⟩
  have site : u = v := congrArg Sigma.fst same
  subst v
  have classed := (dartClass_sameBlock B b a d).mp same
  cases b
  · exact (B u).closed_label classed
  · exact (B u).open_label classed

private abbrev PortCopies (b : Bool) := Σ k : PositiveEdgeBlock w, Ports B k b

private def portOf {b : Bool} (d : EndDarts B b) : PortCopies B b :=
  ⟨d.1,d.2.1⟩

private theorem portOf_eq_of_class {b c : Bool} {a d : EndDarts B b}
    (same : dartClass B c (signedDarts B b a).val = dartClass B c (signedDarts B b d).val) :
    portOf B a = portOf B d := by
  rcases a with ⟨k,⟨u,use⟩,a⟩
  rcases d with ⟨l,⟨v,got⟩,d⟩
  have site : u = v := congrArg Sigma.fst same
  subst v
  have label : (B u).label a.val = (B u).label d.val := physicalLabel_of_class_eq B same
  have direction := a.property.symm.trans (label.trans d.property)
  have key : k = l := PositiveEdgeBlock.side_injective b
    (use.2.symm.trans ((congrArg ((B u).portCode) direction).trans got.2))
  subst l
  rfl

namespace Matching

variable {B} (M : Matching B)

private def portEquiv : PortCopies B true ≃ PortCopies B false :=
  Equiv.sigmaCongrRight M.matchPort

private theorem portOf_endDartMatch (a : EndDarts B true) :
    portOf B (M.endDartMatch a) = M.portEquiv (portOf B a) := rfl

private theorem same_port_swap (b : Bool) (a d : EndDarts B true) (port : portOf B a = portOf B d) :
    dartClass B b (signedDarts B true a).val = dartClass B b (signedDarts B true d).val ↔
      dartClass B (!b) (signedDarts B false (M.endDartMatch a)).val =
        dartClass B (!b) (signedDarts B false (M.endDartMatch d)).val := by
  rcases a with ⟨k,p,a⟩
  rcases d with ⟨l,q,d⟩
  change (⟨k,p⟩ : PortCopies B true) = ⟨l,q⟩ at port
  obtain ⟨code,loc⟩ := Sigma.mk.inj_iff.mp port
  change k = l at code
  subst l
  obtain rfl : p = q := eq_of_heq loc
  let pair := M.portMatch k p
  have out : dartClass B b (signedDarts B true ⟨k,p,a⟩).val =
      dartClass B b (signedDarts B true ⟨k,p,d⟩).val ↔
      localClass B p.val b a.val = localClass B p.val b d.val :=
    dartClass_sameBlock B b a.val d.val
  have incoming : dartClass B (!b) (signedDarts B false (M.endDartMatch ⟨k,p,a⟩)).val =
      dartClass B (!b) (signedDarts B false (M.endDartMatch ⟨k,p,d⟩)).val ↔
      localClass B (M.matchPort k p).val (!b) (pair.dartEquiv a).val =
        localClass B (M.matchPort k p).val (!b) (pair.dartEquiv d).val :=
    dartClass_sameBlock B (!b) (pair.dartEquiv a).val (pair.dartEquiv d).val
  refine out.trans (Iff.trans ?_ incoming.symm)
  cases b
  · exact pair.dartEquiv_closed_open a d
  · exact pair.dartEquiv_open_closed a d

private theorem endDartMatch_class_eq (b : Bool) (a d : EndDarts B true) :
    dartClass B b (signedDarts B true a).val = dartClass B b (signedDarts B true d).val ↔
      dartClass B (!b) (signedDarts B false (M.endDartMatch a)).val =
        dartClass B (!b) (signedDarts B false (M.endDartMatch d)).val := by
  constructor
  · intro same
    exact (M.same_port_swap b a d (portOf_eq_of_class B same)).mp same
  · intro same
    have port : portOf B (M.endDartMatch a) = portOf B (M.endDartMatch d) := portOf_eq_of_class B same
    rw [M.portOf_endDartMatch a,M.portOf_endDartMatch d] at port
    exact (M.same_port_swap b a d (M.portEquiv.injective port)).mpr same

/-- Reversing all darts exchanges the two partitions, with the
correct block at each end. -/
theorem dartMatch_class_eq (b : Bool) (a d : SignedDarts B true) :
    dartClass B b a.val = dartClass B b d.val ↔
      dartClass B (!b) (M.dartMatch a).val = dartClass B (!b) (M.dartMatch d).val := by
  obtain ⟨a,rfl⟩ := (signedDarts B true).surjective a
  obtain ⟨d,rfl⟩ := (signedDarts B true).surjective d
  rw [M.dartMatch_onEnd a,M.dartMatch_onEnd d]
  exact M.endDartMatch_class_eq b a d

private theorem sign_of_class_eq {b : Bool} {a d : Lit (PhysicalEdges B)}
    (same : dartClass B b (M.rawDart a) = dartClass B b (M.rawDart d)) : a.2 = d.2 :=
  congrArg (fun g : Direction E => g.2) ((M.label_rawDart a).trans
    ((physicalLabel_of_class_eq B same).trans (M.label_rawDart d).symm))

/-- The partition defined by reversing the glued open classes is
exactly the original closed partition of the individual vertex blocks. -/
theorem closed_eq_iff_flip_open_eq (a d : Lit (PhysicalEdges B)) :
    dartClass B false (M.rawDart a) = dartClass B false (M.rawDart d) ↔
      dartClass B true (M.rawDart (flip a)) = dartClass B true (M.rawDart (flip d)) := by
  rcases a with ⟨a,b⟩
  rcases d with ⟨d,c⟩
  by_cases same : b = c
  · subst c
    cases b
    · change dartClass B false (M.rawDart (a,false)) = dartClass B false (M.rawDart (d,false)) ↔
        dartClass B true (M.rawDart (a,true)) = dartClass B true (M.rawDart (d,true))
      rw [M.rawDart_neg a,M.rawDart_neg d,M.rawDart_pos a,M.rawDart_pos d]
      exact (M.dartMatch_class_eq true a d).symm
    · change dartClass B false (M.rawDart (a,true)) = dartClass B false (M.rawDart (d,true)) ↔
        dartClass B true (M.rawDart (a,false)) = dartClass B true (M.rawDart (d,false))
      rw [M.rawDart_pos a,M.rawDart_pos d,M.rawDart_neg a,M.rawDart_neg d]
      exact M.dartMatch_class_eq false a d
  · constructor
    · intro h
      exact (same (M.sign_of_class_eq h)).elim
    · intro h
      have back : (!b) = !c := M.sign_of_class_eq h
      have forward : b = c := by simpa only [Bool.not_not] using congrArg Bool.not back
      exact (same forward).elim

end Matching
end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.dartMatch_class_eq
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.closed_eq_iff_flip_open_eq
