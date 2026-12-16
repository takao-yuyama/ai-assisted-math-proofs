import WellNestedWordProblem.RelativeSurfaceMaps.BlockEquations

/-! Match the individual flags and physical darts in all the blocks. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

variable {I E U : Type} {w : Multiword I E} (B : U → VertexBlock w)

abbrev Endpoints (D : U → Type) (direction : ∀ u, D u → Direction E) (b : Bool) :=
  Σ k : PositiveEdgeBlock w, Σ p : Ports B k b, {d : D p.val // direction p.val d = (k.side b).direction}

abbrev Signed (D : U → Type) (direction : ∀ u, D u → Direction E) (b : Bool) :=
  {d : (Σ u, D u) // (direction d.1 d.2).2 = b}

/-- Indexing an actual flag or dart by its occupied port retains its
block index and its original value. -/
private noncomputable def signedEquiv {D : U → Type} {direction : ∀ u, D u → Direction E}
    (occupied : ∀ u d, (B u).HasPort (direction u d)) (b : Bool) :
    Endpoints B D direction b ≃ Signed D direction b := by
  apply Equiv.ofBijective (fun d => ⟨⟨d.2.1.val,d.2.2.val⟩,
    (congrArg Prod.snd d.2.2.property).trans (d.1.side_direction_sign b)⟩)
  constructor
  · rintro ⟨k,⟨u,hu⟩,⟨a,ha⟩⟩ ⟨l,⟨v,hv⟩,⟨c,hc⟩⟩ same
    have raw : (⟨u,a⟩ : Σ u, D u) = ⟨v,c⟩ := congrArg Subtype.val same
    obtain ⟨eq,dep⟩ := Sigma.mk.inj_iff.mp raw
    subst v
    obtain rfl : a = c := eq_of_heq dep
    have key : k = l := PositiveEdgeBlock.side_injective b
      (hu.2.symm.trans ((congrArg ((B u).portCode) (ha.symm.trans hc)).trans hv.2))
    subst l
    rfl
  · rintro ⟨⟨u,d⟩,sign⟩
    let g := direction u d
    let k := PositiveEdgeBlock.ofSide ((B u).portCode g) b sign
    have code : k.side b = (B u).portCode g := PositiveEdgeBlock.ofSide_side _ _ _
    have label : (k.side b).direction = g := congrArg EdgeBlockCode.direction code
    have valid : (B u).AtPort (k.side b) := by
      rw [code]
      exact (B u).atPort_code g (occupied u d)
    exact ⟨⟨k,⟨u,valid⟩,⟨d,label.symm⟩⟩,rfl⟩

abbrev activeFlag (u : U) := Active (B u).phases

def flagDirection (u : U) (f : activeFlag B u) : Direction E :=
  turnGerm (cyclicNext w) (cyclicDir w) f.val

abbrev EndFlags (b : Bool) := Endpoints B (activeFlag B) (flagDirection B) b
abbrev EndDarts (b : Bool) := Endpoints B (fun u => (B u).Dart) (fun u => (B u).label) b
abbrev SignedFlags (b : Bool) := Signed (activeFlag B) (flagDirection B) b
abbrev SignedDarts (b : Bool) := Signed (fun u => (B u).Dart) (fun u => (B u).label) b

noncomputable def signedFlags (b : Bool) : EndFlags B b ≃ SignedFlags B b :=
  signedEquiv B (fun _ f => ⟨⟨f,rfl⟩⟩) b

noncomputable def signedDarts (b : Bool) : EndDarts B b ≃ SignedDarts B b :=
  signedEquiv B (fun u d => (B u).hasPort_of_dart d) b

/-- A flag and its owner are indexed by the same port. -/
def endOwner {b : Bool} (f : EndFlags B b) : EndDarts B b :=
  ⟨f.1,f.2.1,(B f.2.1.val).flagOwner (f.1.side b).direction f.2.2⟩

def signedOwner {b : Bool} (f : SignedFlags B b) : SignedDarts B b :=
  ⟨⟨f.val.1,(B f.val.1).owner f.val.2⟩,
    (congrArg Prod.snd ((B f.val.1).flag_label f.val.2)).trans f.property⟩

@[simp] theorem signedDarts_endOwner {b : Bool} (f : EndFlags B b) :
    signedDarts B b (endOwner B f) = signedOwner B (signedFlags B b f) := rfl

namespace Matching

variable {B} (M : Matching B)

/-- Pair flags by crossing the indicated edge of the peripheral word. -/
def endFlagMatch : EndFlags B true ≃ EndFlags B false :=
  Equiv.sigmaCongrRight (fun k =>
    Equiv.sigmaCongr (M.matchPort k) (fun p => (M.portMatch k p).flags))

/-- Pair the actual darts lying over each matched port. -/
noncomputable def endDartMatch : EndDarts B true ≃ EndDarts B false :=
  Equiv.sigmaCongrRight (fun k =>
    Equiv.sigmaCongr (M.matchPort k) (fun p => (M.portMatch k p).dartEquiv))

theorem endDartMatch_owner (f : EndFlags B true) :
    M.endDartMatch (endOwner B f) = endOwner B (M.endFlagMatch f) := by
  obtain ⟨k,p,f⟩ := f
  exact congrArg
    (fun d : (B (M.matchPort k p).val).PortDarts (opposite k.val.direction) =>
      (⟨k,M.matchPort k p,d⟩ : EndDarts B false))
    ((M.portMatch k p).dartEquiv_flagOwner f)

noncomputable def flagMatch : SignedFlags B true ≃ SignedFlags B false :=
  (signedFlags B true).symm.trans (M.endFlagMatch.trans (signedFlags B false))

noncomputable def dartMatch : SignedDarts B true ≃ SignedDarts B false :=
  (signedDarts B true).symm.trans (M.endDartMatch.trans (signedDarts B false))

@[simp] theorem flagMatch_onEnd (f : EndFlags B true) :
    M.flagMatch (signedFlags B true f) = signedFlags B false (M.endFlagMatch f) := by
  simp [flagMatch]

@[simp] theorem dartMatch_onEnd (d : EndDarts B true) :
    M.dartMatch (signedDarts B true d) = signedDarts B false (M.endDartMatch d) := by
  simp [dartMatch]

/-- Crossing an individual flag crosses its physical dart as well. -/
theorem dartMatch_owner (f : SignedFlags B true) :
    M.dartMatch (signedOwner B f) = signedOwner B (M.flagMatch f) := by
  obtain ⟨f,rfl⟩ := (signedFlags B true).surjective f
  rw [← signedDarts_endOwner,dartMatch_onEnd,M.endDartMatch_owner,
    signedDarts_endOwner,flagMatch_onEnd]

/-- The flag on the other end has exactly the phase and sense dictated
by the cyclic boundary word. -/
theorem flagMatch_cross (f : SignedFlags B true) :
    (M.flagMatch f).val.2.val = cross (cyclicNext w) f.val.2.val := by
  obtain ⟨⟨k,p,f⟩,rfl⟩ := (signedFlags B true).surjective f
  rw [flagMatch_onEnd]
  exact (M.portMatch k p).crosses f

theorem flagMatch_symm_cross (f : SignedFlags B false) :
    (M.flagMatch.symm f).val.2.val = cross (cyclicNext w) f.val.2.val := by
  obtain ⟨f,rfl⟩ := M.flagMatch.surjective f
  rw [Equiv.symm_apply_apply,M.flagMatch_cross,WellNestedWordProblem.GraphPair.cross_cross]

theorem dartMatch_label (d : SignedDarts B true) :
    (B (M.dartMatch d).val.1).label (M.dartMatch d).val.2 =
      opposite ((B d.val.1).label d.val.2) := by
  obtain ⟨⟨k,p,d⟩,rfl⟩ := (signedDarts B true).surjective d
  rw [dartMatch_onEnd]
  have lab := ((M.portMatch k p).dartEquiv d).property
  exact lab.trans (congrArg opposite d.property).symm

end Matching
end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.dartMatch_owner
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.flagMatch_cross
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.dartMatch_label
