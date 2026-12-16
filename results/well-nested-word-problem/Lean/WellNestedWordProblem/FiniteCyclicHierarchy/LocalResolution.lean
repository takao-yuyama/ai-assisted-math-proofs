import WellNestedWordProblem.FiniteCyclicHierarchy.Tracks

/-! Resolve a complex at a vertex of the target tree. Its directions are
the incident tree edges. A source vertex sitting at the target vertex
gets its own mark. Otherwise a local vertex is a component of the edges
crossing out in one direction. Local triangles are the images of source
triangles with three distinct directions or marks. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution

variable {V D : Type} (X : Complex V) (branch : V → Option D)

def tag (v : V) : V ⊕ D := (branch v).elim (.inl v) Sum.inr

open Classical in
noncomputable def color (d : D) (v : V) : Bool := decide (branch v = some d)

abbrev Vertex := {x : V // branch x = none} ⊕ ((d : D) × X.Track (color branch d))

def vertexTag : Vertex X branch → V ⊕ D
  | .inl x => .inl x.val
  | .inr d => .inr d.1

def portCrossing {x y : V} {d : D} (edge : X.graph.Adj x y)
    (different : tag branch x ≠ tag branch y) (hx : branch x = some d) :
    X.Crossing (color branch d) :=
  ⟨y, x, edge.symm, by
    have away : branch y ≠ some d := fun hy => different (by simp [tag, hx, hy])
    simp [color, away], by simp [color, hx]⟩

/-- The port of an edge at its source. Its target defines the crossing
when the source is mapped to a direction. -/
noncomputable def port {x y : V} (edge : X.graph.Adj x y)
    (different : tag branch x ≠ tag branch y) : Vertex X branch :=
  match hx : branch x with
  | none => .inl ⟨x, hx⟩
  | some d => .inr ⟨d, X.track _ (portCrossing X branch edge different hx)⟩

theorem port_of_none {x y : V} (edge : X.graph.Adj x y) (diff : tag branch x ≠ tag branch y)
    (hx : branch x = none) : port X branch edge diff = .inl ⟨x, hx⟩ := by
  unfold port
  split
  · rfl
  · rename_i d h
    rw [hx] at h
    cases h

theorem port_of_some {x y : V} {d : D}
    (edge : X.graph.Adj x y) (diff : tag branch x ≠ tag branch y) (hx : branch x = some d) :
    port X branch edge diff = .inr ⟨d, X.track _ (portCrossing X branch edge diff hx)⟩ := by
  unfold port
  split
  · rename_i h
    rw [hx] at h
    cases h
  · rename_i d' h
    have same := Option.some.inj (h.symm.trans hx)
    subst d'
    rfl

theorem vertexTag_port {x y : V} (edge : X.graph.Adj x y)
    (different : tag branch x ≠ tag branch y) :
    vertexTag X branch (port X branch edge different) = tag branch x := by
  cases hx : branch x with
  | none => simp [port_of_none X branch edge different hx, tag, vertexTag, hx]
  | some d => simp [port_of_some X branch edge different hx, tag, vertexTag, hx]

theorem ports_same_source {x y z : V} (face : X.face x y z)
    (xy : tag branch x ≠ tag branch y) (xz : tag branch x ≠ tag branch z) :
    port X branch (X.side face) xy = port X branch (X.side (X.rotate (X.rotate face))).symm xz := by
  cases hx : branch x with
  | none => rw [port_of_none X branch _ xy hx, port_of_none X branch _ xz hx]
  | some d =>
    let e : X.Crossing (color branch d) :=
      ⟨y, x, (X.side face).symm, by
        have away : branch y ≠ some d := fun hy => xy (by simp [tag, hx, hy])
        simp [color, away], by simp [color, hx]⟩
    let f : X.Crossing (color branch d) :=
      ⟨z, x, X.side (X.rotate (X.rotate face)), by
        have away : branch z ≠ some d := fun hz => xz (by simp [tag, hx, hz])
        simp [color, away], by simp [color, hx]⟩
    have eq : X.track _ e = X.track _ f := Quotient.sound (.rel _ _ (.target e f rfl face))
    rw [port_of_some X branch _ xy hx, port_of_some X branch _ xz hx]
    exact
      congrArg (fun q => (Sum.inr ⟨d, q⟩ : Vertex X branch)) eq

theorem ports_of_same_tag {x y z : V} (face : X.face x y z)
    (xy : tag branch x ≠ tag branch y) (xz : tag branch x ≠ tag branch z)
    (same : tag branch y = tag branch z) :
    port X branch (X.side face).symm (Ne.symm xy) =
      port X branch (X.side (X.rotate (X.rotate face))) (Ne.symm xz) := by
  cases hy : branch y with
  | none =>
    cases hz : branch z with
    | none =>
      have yz : y = z := Sum.inl.inj (by simpa only [tag, hy, hz, Option.elim_none] using same)
      exact ((X.side (X.rotate face)).ne yz).elim
    | some d => simp [tag, hy, hz] at same
  | some d =>
    have hz : branch z = some d := by
      cases hz : branch z with
      | none => simp [tag, hy, hz] at same
      | some d' =>
        have s : (Sum.inr d : V ⊕ D) = Sum.inr d' := by simpa only [tag, hy, hz, Option.elim_some] using same
        have eq : d = d' := Sum.inr.inj s
        simp [eq]
    let e : X.Crossing (color branch d) :=
      ⟨x, y, X.side face, by
        have away : branch x ≠ some d := fun hx => xy (by simp [tag, hx, hy])
        simp [color, away], by simp [color, hy]⟩
    let f : X.Crossing (color branch d) :=
      ⟨x, z, (X.side (X.rotate (X.rotate face))).symm, by
        have away : branch x ≠ some d := fun hx => xy (by simp [tag, hx, hy])
        simp [color, away], by simp [color, hz]⟩
    have eq : X.track _ e = X.track _ f := Quotient.sound (.rel _ _ (.source e f rfl face))
    rw [port_of_some X branch _ _ hy, port_of_some X branch _ _ hz]
    exact
      congrArg (fun q => (Sum.inr ⟨d, q⟩ : Vertex X branch)) eq

def graph : SimpleGraph (Vertex X branch) where
  Adj u v := ∃ (x y : V) (edge : X.graph.Adj x y) (h : tag branch x ≠ tag branch y),
    port X branch edge h = u ∧ port X branch edge.symm (Ne.symm h) = v
  symm := ⟨by
    rintro u v ⟨x, y, e, h, rfl, rfl⟩
    exact ⟨y, x, e.symm, Ne.symm h, rfl, rfl⟩⟩
  loopless := ⟨by
    rintro u ⟨x, y, e, h, first, second⟩
    apply h
    simpa only [vertexTag_port] using congrArg (vertexTag X branch) (first.trans second.symm)⟩

def faceImage (u v w : Vertex X branch) : Prop :=
  ∃ (x y z : V) (face : X.face x y z) (xy : tag branch x ≠ tag branch y)
    (yz : tag branch y ≠ tag branch z) (zx : tag branch z ≠ tag branch x),
    port X branch (X.side face) xy = u ∧
    port X branch (X.side (X.rotate face)) yz = v ∧
    port X branch (X.side (X.rotate (X.rotate face))) zx = w

def complex : Complex (Vertex X branch) where
  graph := graph X branch
  face := faceImage X branch
  rotate := by
    rintro u v w ⟨x, y, z, f, xy, yz, zx, rfl, rfl, rfl⟩
    exact ⟨y, z, x, X.rotate f, yz, zx, xy, rfl, rfl, rfl⟩
  swap := by
    rintro u v w ⟨x, y, z, f, xy, yz, zx, rfl, rfl, rfl⟩
    exact ⟨y, x, z, X.swap f, Ne.symm xy, Ne.symm zx, Ne.symm yz,
      ports_same_source X branch (X.swap f) (Ne.symm xy) yz,
      (ports_same_source X branch f xy (Ne.symm zx)).symm,
      (ports_same_source X branch (X.rotate (X.rotate f)) zx (Ne.symm yz)).symm⟩
  side := by
    rintro u v w ⟨x, y, z, f, xy, yz, _, rfl, rfl, rfl⟩
    exact ⟨x, y, X.side f, xy, rfl, ports_same_source X branch (X.swap f) (Ne.symm xy) yz⟩

private def Crosses (x y : V) : Prop :=
  X.graph.Adj x y ∧ tag branch x ≠ tag branch y

private theorem Crosses.symm {X : Complex V} {branch : V → Option D} {x y : V}
    (h : Crosses X branch x y) : Crosses X branch y x :=
  ⟨h.1.symm, Ne.symm h.2⟩

noncomputable def pullback (w : Cochain (Vertex X branch)) : Cochain V := by
  classical
  let value (x y : V) := if h : Crosses X branch x y then
    w.value (port X branch h.1 h.2) (port X branch h.1.symm (Ne.symm h.2)) else 0
  refine ⟨value, ?_, ?_⟩
  · intro x y
    by_cases h : Crosses X branch x y
    · simpa [value, h, h.symm] using
        w.symm (port X branch h.1 h.2) (port X branch h.1.symm (Ne.symm h.2))
    · simp [value, h, show ¬ Crosses X branch y x from fun k => h k.symm]
  · intro x
    simp [value, Crosses]

private theorem pullback_across (w : Cochain (Vertex X branch)) {x y : V}
    (edge : X.graph.Adj x y) (h : tag branch x ≠ tag branch y) :
    (pullback X branch w).value x y =
      w.value (port X branch edge h) (port X branch edge.symm (Ne.symm h)) := by
  classical
  simp [pullback, show Crosses X branch x y from ⟨edge, h⟩]

private theorem pullback_same (w : Cochain (Vertex X branch)) {x y : V}
    (h : tag branch x = tag branch y) : (pullback X branch w).value x y = 0 := by
  classical
  simp [pullback, Crosses, h]

/-- Pulling a cochain back across a resolution preserves closedness.
A two-direction triangle has two edges with the same local image. -/
theorem pullback_closed {w : Cochain (Vertex X branch)} (closed : (complex X branch).Closed w) :
    X.Closed (pullback X branch w) := by
  let W := pullback X branch w
  have two {x y z : V} (face : X.face x y z) (xy : tag branch x ≠ tag branch y)
      (same : tag branch y = tag branch z) : W.value x y = W.value x z := by
    have xz : tag branch x ≠ tag branch z := fun eq => xy (eq.trans same.symm)
    rw [pullback_across X branch w (X.side face) xy,
      pullback_across X branch w (X.side (X.rotate (X.rotate face))).symm xz,
      ports_same_source X branch face xy xz, ports_of_same_tag X branch face xy xz same]
  intro x y z face
  by_cases xy : tag branch x = tag branch y
  · rw [pullback_same X branch w xy, zero_add]
    by_cases yz : tag branch y = tag branch z
    · rw [pullback_same X branch w yz, pullback_same X branch w (xy.trans yz)]
    · have eq := two (X.rotate (X.rotate face)) (Ne.symm (fun h => yz (xy.symm.trans h))) xy
      exact (W.symm y z).trans (eq.symm.trans (W.symm z x))
  · by_cases yz : tag branch y = tag branch z
    · rw [pullback_same X branch w yz, add_zero]
      exact two face xy yz
    · by_cases xz : tag branch x = tag branch z
      · have eq := two (X.swap face) (Ne.symm xy) xz
        rw [pullback_same X branch w xz, W.symm x y, eq, add_self_modTwo]
      · have equation := closed (show (complex X branch).face
            (port X branch (X.side face) xy)
            (port X branch (X.side (X.rotate face)) yz)
            (port X branch (X.side (X.rotate (X.rotate face))) (Ne.symm xz)) from
            ⟨x, y, z, face, xy, yz, Ne.symm xz, rfl, rfl, rfl⟩)
        rw [pullback_across X branch w (X.side face) xy,
          pullback_across X branch w (X.side (X.rotate face)) yz,
          pullback_across X branch w (X.side (X.rotate (X.rotate face))).symm xz,
          ports_same_source X branch (X.swap face) (Ne.symm xy) yz,
          ports_same_source X branch (X.swap (X.rotate face)) (Ne.symm yz) (Ne.symm xz),
          ← ports_same_source X branch face xy xz]
        exact equation

/-- Every closed cochain admits a potential on the local resolution. -/
theorem exact_of_source (exactness : X.Exact) : (complex X branch).Exact := by
  classical
  intro w closed
  obtain ⟨f, hf⟩ := exactness _ (pullback_closed X branch closed)
  have sameDirection (d : D) (e k : X.Crossing (color branch d))
      (h : Relation.EqvGen (X.CrossingStep (color branch d)) e k) : f e.target = f k.target := by
    induction h with
    | rel a b h =>
      cases h with
      | source _ face =>
        have aD : branch a.target = some d := of_decide_eq_true a.to_true
        have bD : branch b.target = some d := of_decide_eq_true b.to_true
        have same : tag branch a.target = tag branch b.target := by simp [tag, aD, bD]
        have eq := hf (X.side (X.rotate face))
        rw [pullback_same X branch w same] at eq
        simpa only [add_zero] using add_eq_iff_eq_add.mp eq
      | target same _ => exact congrArg f same
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  let potential (u : Vertex X branch) : ZMod 2 :=
    match u with
    | .inl x => f x.val
    | .inr ⟨d, comp⟩ =>
      let p : X.Track (color branch d) → ZMod 2 := Quotient.lift (fun e => f e.target) (sameDirection d)
      p comp
  have read {x y : V} (edge : X.graph.Adj x y) (h : tag branch x ≠ tag branch y) :
      potential (port X branch edge h) = f x := by
    cases eq : branch x with
    | none => rw [port_of_none X branch _ _ eq]
    | some d => rw [port_of_some X branch _ _ eq]; rfl
  refine ⟨potential, ?_⟩
  rintro u v ⟨x, y, edge, diff, rfl, rfl⟩
  rw [read, read, hf edge, pullback_across X branch w edge diff]

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution.exact_of_source
