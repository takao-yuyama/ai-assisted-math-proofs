import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiBlockPorts

/-! A match on flags determines the match of the actual darts of a port. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

variable {I E : Type} {w : Multiword I E}

abbrev PortDarts (B : VertexBlock w) (g : Direction E) :=
  {d : B.Dart // B.label d = g}

def flagOwner (B : VertexBlock w) (g : Direction E) (f : B.PortFlags g) : B.PortDarts g :=
  ⟨B.owner f.val, (B.flag_label f.val).trans f.property⟩

theorem flagOwner_surjective (B : VertexBlock w) (g : Direction E) :
    Function.Surjective (B.flagOwner g) := by
  intro d
  obtain ⟨f, eq⟩ := B.owner_onto d.val
  have direction : turnGerm (cyclicNext w) (cyclicDir w) f.val = g :=
    (B.flag_label f).symm.trans ((congrArg B.label eq).trans d.property)
  exact ⟨⟨f,direction⟩,Subtype.ext eq⟩

namespace PortMatch

variable {B C : VertexBlock w} {g : Direction E} (m : B.PortMatch C g)

private noncomputable def onDart (d : B.PortDarts g) : C.PortDarts (opposite g) :=
  C.flagOwner (opposite g) (m.flags (Function.surjInv (B.flagOwner_surjective g) d))

private theorem onDart_flagOwner (f : B.PortFlags g) :
    m.onDart (B.flagOwner g f) = C.flagOwner (opposite g) (m.flags f) := by
  have eq := Function.rightInverse_surjInv (B.flagOwner_surjective g) (B.flagOwner g f)
  exact Subtype.ext ((m.dart_eq _ _).mp (congrArg Subtype.val eq))

/-- The flag bijection descends to a bijection of physical darts. -/
noncomputable def dartEquiv : B.PortDarts g ≃ C.PortDarts (opposite g) := by
  apply Equiv.ofBijective m.onDart
  constructor
  · intro d e eq
    obtain ⟨f,rfl⟩ := B.flagOwner_surjective g d
    obtain ⟨h,rfl⟩ := B.flagOwner_surjective g e
    rw [m.onDart_flagOwner,m.onDart_flagOwner] at eq
    exact Subtype.ext ((m.dart_eq _ _).mpr (congrArg Subtype.val eq))
  · intro d
    obtain ⟨f,rfl⟩ := C.flagOwner_surjective (opposite g) d
    obtain ⟨h,rfl⟩ := m.flags.surjective f
    exact ⟨B.flagOwner g h,m.onDart_flagOwner h⟩

theorem dartEquiv_flagOwner (f : B.PortFlags g) :
    m.dartEquiv (B.flagOwner g f) = C.flagOwner (opposite g) (m.flags f) :=
  m.onDart_flagOwner f

theorem dartEquiv_open_closed (a b : B.PortDarts g) :
    B.openClass a.val = B.openClass b.val ↔
      C.closedClass (m.dartEquiv a).val = C.closedClass (m.dartEquiv b).val := by
  obtain ⟨f,rfl⟩ := B.flagOwner_surjective g a
  obtain ⟨h,rfl⟩ := B.flagOwner_surjective g b
  rw [m.dartEquiv_flagOwner,m.dartEquiv_flagOwner]
  exact m.open_closed f h

theorem dartEquiv_closed_open (a b : B.PortDarts g) :
    B.closedClass a.val = B.closedClass b.val ↔
      C.openClass (m.dartEquiv a).val = C.openClass (m.dartEquiv b).val := by
  obtain ⟨f,rfl⟩ := B.flagOwner_surjective g a
  obtain ⟨h,rfl⟩ := B.flagOwner_surjective g b
  rw [m.dartEquiv_flagOwner,m.dartEquiv_flagOwner]
  exact m.closed_open f h

end PortMatch
end WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.PortMatch.dartEquiv_flagOwner
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.PortMatch.dartEquiv_open_closed
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock.PortMatch.dartEquiv_closed_open
