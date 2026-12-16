import WellNestedWordProblem.FiniteCyclicHierarchy.Tracks

/-! Crossing components can be transported along maps of complexes. They
can also be read from the other end of the same edge of the target tree. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

variable {V W : Type} {X : Complex V} {Y : Complex W}
variable {c : V → Bool} {d : W → Bool}

def Crossing.map (f : V → W) (preserve : ∀ ⦃x y⦄, X.graph.Adj x y → Y.graph.Adj (f x) (f y))
    (color : ∀ x, d (f x) = c x) (e : X.Crossing c) : Y.Crossing d :=
  ⟨f e.source, f e.target, preserve e.edge,
    (color e.source).trans e.from_false, (color e.target).trans e.to_true⟩

def mapTrack (f : V → W) (preserve : ∀ ⦃x y⦄, X.graph.Adj x y → Y.graph.Adj (f x) (f y))
    (face : ∀ ⦃x y z⦄, X.face x y z → Y.face (f x) (f y) (f z))
    (color : ∀ x, d (f x) = c x) : X.Track c → Y.Track d := by
  let move := Crossing.map f preserve color
  apply Quotient.map move
  intro e h same
  change Relation.EqvGen (X.CrossingStep c) e h at same
  change Relation.EqvGen (Y.CrossingStep d) (move e) (move h)
  induction same with
  | rel e h step =>
    cases step with
    | source same triangle => exact .rel _ _ (.source _ _ (congrArg f same) (face triangle))
    | target same triangle => exact .rel _ _ (.target _ _ (congrArg f same) (face triangle))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

@[simp] theorem mapTrack_mk (f : V → W)
    (preserve : ∀ ⦃x y⦄, X.graph.Adj x y → Y.graph.Adj (f x) (f y))
    (face : ∀ ⦃x y z⦄, X.face x y z → Y.face (f x) (f y) (f z))
    (color : ∀ x, d (f x) = c x) (e : X.Crossing c) :
    mapTrack f preserve face color (X.track c e) = Y.track d (Crossing.map f preserve color e) := rfl

variable {d' : V → Bool}

def Crossing.flip (opposite : ∀ x, d' x = !(c x)) (e : X.Crossing c) : X.Crossing d' :=
  ⟨e.target, e.source, e.edge.symm, by rw [opposite, e.to_true]; rfl, by rw [opposite, e.from_false]; rfl⟩

def flipTrack (opposite : ∀ x, d' x = !(c x)) : X.Track c → X.Track d' := by
  let flip := Crossing.flip (X := X) opposite
  apply Quotient.map flip
  intro e h same
  change Relation.EqvGen (X.CrossingStep c) e h at same
  change Relation.EqvGen (X.CrossingStep d') (flip e) (flip h)
  induction same with
  | rel e h step =>
    cases step with
    | source same triangle => exact .rel _ _ (.target _ _ same triangle)
    | target same triangle => exact .rel _ _ (.source _ _ same triangle)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

@[simp] theorem flipTrack_mk (opposite : ∀ x, d' x = !(c x)) (e : X.Crossing c) :
    flipTrack opposite (X.track c e) = X.track d' (Crossing.flip opposite e) := rfl

theorem flipTrack_flipTrack (first : ∀ x, d' x = !(c x)) (second : ∀ x, c x = !(d' x))
    (q : X.Track c) : flipTrack second (flipTrack first q) = q := by
  induction q using Quotient.inductionOn with
  | _ e =>
    change X.track c (Crossing.flip second (Crossing.flip first e)) = X.track c e
    exact congrArg (X.track c) (Crossing.ext rfl rfl)

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex
