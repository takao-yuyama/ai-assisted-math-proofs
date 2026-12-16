import WellNestedWordProblem.FiniteCyclicHierarchy.Complex
import WNGeometryHyperbolicWall
import WNPlaneCyclic

/-! The initial complex for the hierarchy is the flag complex of the marked
word metric at Rips radius. Translate one vertex of each triangle to the
identity to see that the triangle orbits form a finite type. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open WellNestedWordProblem.Geometry MullerSchupp.CenterGeometry
attribute [local instance] WNPlane.projectInstance

section PathIntegral

open WellNestedWordProblem.Geometry.CutFrontier
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex

variable {V : Type} {E : V → V → Prop}

private def integral (w : Cochain V) : {x y : V} → Path E x y → ZMod 2
  | _, _, .nil _ => 0
  | x, _, @Path.cons _ _ _ y _ _ p => w.value x y + integral w p

private theorem integral_append (w : Cochain V) {x y z : V}
    (p : Path E x y) (q : Path E y z) :
    integral w (p.append q) = integral w p + integral w q := by
  induction p with
  | nil => simp [Path.append, integral]
  | cons e p ih => simp [Path.append, integral, ih, add_assoc]

private theorem integral_homotopic (w : Cochain V)
    (closed : ∀ x y z, E x y → E y z → E x z → w.value x y + w.value y z = w.value x z)
    {x y : V} {p q : Path E x y} (h : Homotopic E p q) :
    integral w p = integral w q := by
  induction h with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | join _ _ ih jh => simp only [integral_append, ih, jh]
  | @cancel x y _ _ =>
    simp [integral, one, w.symm y x, add_self_modTwo]
  | @triangle x y z e f g =>
    simpa [integral, one] using closed x y z e f g

private theorem exists_potential (w : Cochain V) (o : V)
    (reach : ∀ x y, Nonempty (Path E x y)) (simple : SimplyConnected E)
    (closed : ∀ x y z, E x y → E y z → E x z → w.value x y + w.value y z = w.value x z) :
    ∃ f : V → ZMod 2, ∀ x y, E x y → f x + f y = w.value x y := by
  classical
  let p (x : V) := Classical.choice (reach o x)
  let q (x : V) := Classical.choice (reach x o)
  refine ⟨fun x => integral w (p x), fun x y xy => ?_⟩
  have route := integral_homotopic w closed
    (simple o ((p x).append ((one xy).append (q y))))
  have back := integral_homotopic w closed (simple o ((p y).append (q y)))
  simp only [integral_append, one, integral, zero_add, add_assoc] at route back
  have equal : integral w (p x) + w.value x y = integral w (p y) :=
    add_right_cancel (by simpa only [add_assoc] using route.trans back.symm)
  apply (add_eq_iff_eq_add).mpr
  rw [add_comm (integral w (p y)), ← add_eq_iff_eq_add]
  exact equal

end PathIntegral

variable {G T : Type} [Group G] {ev : T → G}

def ripsGraph (m : Marking ev) (R : ℕ) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (wordDistance m).d x y ≤ R
  symm := ⟨fun {x y} h => ⟨Ne.symm h.1, (wordDistance m).symm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def ripsComplex (m : Marking ev) (R : ℕ) : Complex G := Complex.flag (ripsGraph m R)

private theorem word_separates (m : Marking ev) (x y : G) :
    (wordDistance m).d x y = 0 → x = y := by
  intro distZero
  obtain ⟨w, read, len⟩ := m.shortest (x⁻¹ * y)
  have w_length : w.length = 0 := len.trans distZero
  have nil := List.eq_nil_of_length_eq_zero w_length
  subst w
  change 1 = x⁻¹ * y at read
  have := congrArg (x * ·) read
  simpa only [mul_one, mul_inv_cancel_left] using this

theorem rips_connected (m : Marking ev) (R : ℕ) (wide : 1 ≤ R) :
    (ripsGraph m R).Connected := by
  let D := wordDistance m
  have down (x : G) : (ripsGraph m R).Reachable x 1 := by
    generalize bound : D.d x 1 = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases zero : n = 0
      · obtain rfl := word_separates m x 1 (bound.trans zero)
        exact SimpleGraph.Reachable.rfl
      · obtain ⟨p, step, closer⟩ := Walls.word_geodesic m x 1 1 (show 1 ≤ D.d x 1 by omega)
        change D.d x p = 1 at step
        change D.d p 1 + 1 = D.d x 1 at closer
        have adj : (ripsGraph m R).Adj x p := ⟨fun same => by
          have sameDist : D.d x p = 0 := by rw [← same, D.refl]
          omega, (show D.d x p ≤ R by omega)⟩
        exact adj.reachable.trans (ih (D.d p 1) (by omega) p rfl)
  exact ⟨fun x y => (down x).trans (down y).symm⟩

private def toRipsPath (m : Marking ev) {R : ℕ} {x y : G} :
    (ripsGraph m R).Walk x y → CutFrontier.Path (fun u v => (wordDistance m).d u v ≤ R) x y
  | .nil => .nil x
  | .cons e p => .cons e.2 (toRipsPath m p)

theorem rips_exact (m : Marking ev) (C R : ℕ) (wide : 2 * C + 1 ≤ R)
    (hyp : Rips.FourPoint (wordDistance m) C) : (ripsComplex m R).Exact := by
  intro w closed
  have faces (x y z : G) (xy : (wordDistance m).d x y ≤ R)
      (yz : (wordDistance m).d y z ≤ R) (xz : (wordDistance m).d x z ≤ R) :
      w.value x y + w.value y z = w.value x z := by
    by_cases exy : x = y
    · subst y; rw [w.diag, zero_add]
    by_cases eyz : y = z
    · subst z; rw [w.diag, add_zero]
    by_cases exz : x = z
    · subst z; rw [w.symm y x, Complex.add_self_modTwo, w.diag]
    exact closed ⟨⟨exy, xy⟩, ⟨eyz, yz⟩, ⟨Ne.symm exz, (wordDistance m).symm x z ▸ xz⟩⟩
  have reach (x y : G) :
      Nonempty (CutFrontier.Path (fun u v => (wordDistance m).d u v ≤ R) x y) := by
    have paths : Nonempty ((ripsGraph m R).Walk x y) := (rips_connected m R (by omega)).preconnected x y
    exact paths.map (toRipsPath m)
  have simple := Rips.simply_connected (wordDistance m) C R wide (word_separates m) hyp
    (Walls.word_geodesic m)
  obtain ⟨f, integrate⟩ := exists_potential w 1 reach simple faces
  exact ⟨f, fun {_ _} xy => integrate _ _ xy.2⟩

theorem rips_preserves (m : Marking ev) (R : ℕ) : (ripsComplex m R).Preserves (G := G) := by
  have adj (g : G) {x y : G} (h : (ripsGraph m R).Adj x y) :
      (ripsGraph m R).Adj (g • x) (g • y) := by
    refine ⟨fun eq => h.1 (mul_left_cancel eq), ?_⟩
    change MullerSchupp.CenterGeometry.dist m.norm (g * x) (g * y) ≤ R
    exact (MullerSchupp.CenterGeometry.dist_translate m.norm g x y).symm ▸ h.2
  exact ⟨fun g {_ _} h => adj g h, fun g {_ _ _} h => ⟨adj g h.1, adj g h.2.1, adj g h.2.2⟩⟩

theorem rips_free_edges (m : Marking ev) (R : ℕ) : (ripsComplex m R).FreeEdges (G := G) := by
  intro g x y _ fixed _
  change g * x = x at fixed
  exact mul_right_cancel (fixed.trans (one_mul x).symm)

theorem rips_finite_face_orbits (m : Marking ev) (R : ℕ) :
    (ripsComplex m R).FiniteFaceOrbits (rips_preserves m R) := by
  let _ := (ripsComplex m R).faceAction (rips_preserves m R)
  let B : Set G := {x | (wordDistance m).d 1 x ≤ R}
  let _ : Finite B := ((MullerSchupp.Treewidth.finiteBall m 1 R).finite_toSet.subset
    (fun x hx => MullerSchupp.Treewidth.contains_ball m 1 x R hx) : B.Finite).to_subtype
  let Z := {k : B × B // (ripsComplex m R).face 1 k.1 k.2}
  let rep (k : Z) : (ripsComplex m R).OrderedFace := ⟨(1, k.val.1, k.val.2), k.property⟩
  apply Finite.of_surjective (fun k : Z => (⟦rep k⟧ : MulAction.orbitRel.Quotient G _))
  intro q
  induction q using Quotient.inductionOn with
  | _ f =>
    let g := f.val.1⁻¹
    have face := (rips_preserves m R).face g f.property
    rw [show g • f.val.1 = 1 from inv_mul_cancel _] at face
    let z : Z := ⟨(⟨g • f.val.2.1, face.1.2⟩,
      ⟨g • f.val.2.2, ((show (ripsGraph m R).Adj (g • f.val.2.2) 1 from face.2.2).symm).2⟩), face⟩
    refine ⟨z, Quotient.sound ?_⟩
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨g, ?_⟩
    apply Subtype.ext
    exact Prod.ext (inv_mul_cancel _) rfl

end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.rips_exact
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.rips_finite_face_orbits
