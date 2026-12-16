import WellNestedWordProblem.FiniteCyclicHierarchy.ConeBlocks
import Mathlib.Tactic.Abel

/-! A cut in the incidence graph of cone components can be integrated
directly in each vertex link, then made compatible using exactness in
the original complex. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

open Classical in
noncomputable def classBit (C : X.ConeBlock) (t : X.OrderedFace) : ZMod 2 :=
  if X.cone t = C then 1 else 0

open Classical in
private noncomputable def linkBit (a b : V) (C : X.ConeBlock) (y : V) : ZMod 2 :=
  if y ≠ b ∧ ∃ (z : V) (f : X.face a b z),
    X.cone (X.ordered f) = C ∧ (X.linkAway a b).Reachable y z then 1 else 0

private theorem linkBit_zero (a b : V) (C : X.ConeBlock) : X.linkBit a b C b = 0 := by
  classical
  simp [linkBit]

private theorem linkBit_on (a b : V) (C : X.ConeBlock) {y : V} (f : X.face a b y) :
    X.linkBit a b C y = X.classBit C (X.ordered f) := by
  classical
  have marks : (y ≠ b ∧ ∃ (z : V) (g : X.face a b z),
      X.cone (X.ordered g) = C ∧ (X.linkAway a b).Reachable y z) ↔ X.cone (X.ordered f) = C :=
    ⟨fun ⟨_, z, g, marked, reach⟩ => (X.cone_of_linkAway f g reach).trans marked,
      fun marked => ⟨(X.side (X.rotate f)).ne.symm, y, f, marked, .rfl⟩⟩
  simp only [linkBit, classBit, marks]

private theorem linkBit_const (a b : V) (C : X.ConeBlock) {y z : V} (adj : (X.linkAway a b).Adj y z) :
    X.linkBit a b C y = X.linkBit a b C z := by
  classical
  have same :
      (∃ (w : V) (f : X.face a b w), X.cone (X.ordered f) = C ∧ (X.linkAway a b).Reachable y w) ↔
      (∃ (w : V) (f : X.face a b w), X.cone (X.ordered f) = C ∧ (X.linkAway a b).Reachable z w) :=
    ⟨fun ⟨w, f, c, p⟩ => ⟨w, f, c, adj.reachable.symm.trans p⟩,
      fun ⟨w, f, c, p⟩ => ⟨w, f, c, adj.reachable.trans p⟩⟩
  have eq : (y ≠ b ∧ ∃ (w : V) (f : X.face a b w),
      X.cone (X.ordered f) = C ∧ (X.linkAway a b).Reachable y w) ↔
      (z ≠ b ∧ ∃ (w : V) (f : X.face a b w),
      X.cone (X.ordered f) = C ∧ (X.linkAway a b).Reachable z w) :=
    ⟨fun h => ⟨adj.2.1, same.mp h.2⟩, fun h => ⟨adj.1, same.mpr h.2⟩⟩
  simp only [linkBit, eq]

open Classical in
private theorem linkBit_triangle (C : X.ConeBlock) {a b y z : V} (f : X.face a y z) :
    X.linkBit a b C y + X.linkBit a b C z =
      ((if y = b then 1 else 0) + (if z = b then 1 else 0)) * X.classBit C (X.ordered f) := by
  classical
  have yz : y ≠ z := (X.side (X.rotate f)).ne
  by_cases first : y = b
  · subst y
    rw [linkBit_zero, linkBit_on X a b C f]
    simp [Ne.symm yz]
  · by_cases second : z = b
    · subst z
      have swapped := X.rotate (X.swap f)
      rw [linkBit_zero, linkBit_on X a b C swapped]
      have eq := X.cone_swapLast (X.ordered f)
      change X.cone (X.ordered swapped) = X.cone (X.ordered f) at eq
      simp [first, classBit, eq]
    · have eq := X.linkBit_const a b C (show (X.linkAway a b).Adj y z from ⟨first, second, f⟩)
      simp [first, second, eq, add_self_modTwo]

open Classical in
private noncomputable def edgeBit (a b x y : V) : ZMod 2 := if s(x, y) = s(a, b) then 1 else 0

private theorem edgeBit_symm (a b x y : V) : edgeBit a b x y = edgeBit a b y x := by
  classical
  unfold edgeBit
  rw [Sym2.eq_swap (a := x) (b := y)]

open Classical in
private noncomputable def localBit (a b : V) (C : X.ConeBlock) (x y : V) : ZMod 2 :=
  if x = a then X.linkBit a b C y else if x = b then X.linkBit b a C y else 0

private theorem localBit_triangle (a b : V) (ne : a ≠ b) (C : X.ConeBlock) {x y z : V}
    (f : X.face x y z) :
    X.localBit a b C x y + X.localBit a b C x z =
      (edgeBit a b x y + edgeBit a b x z) * X.classBit C (X.ordered f) := by
  classical
  by_cases xa : x = a
  · subst x
    have reads (v : V) : s(a, v) = s(a, b) ↔ v = b :=
      ⟨fun eq => (Sym2.eq_iff.mp eq).elim And.right (fun h => (ne h.1).elim),
        fun eq => by rw [eq]⟩
    simpa [localBit, edgeBit, reads] using X.linkBit_triangle (b := b) C f
  · by_cases xb : x = b
    · subst x
      have reads (v : V) : s(b, v) = s(a, b) ↔ v = a :=
        ⟨fun eq => (Sym2.eq_iff.mp eq).elim (fun h => (ne h.1.symm).elim) And.right,
          fun eq => by rw [eq, Sym2.eq_swap]⟩
      simpa [localBit, edgeBit, xa, reads] using X.linkBit_triangle (b := a) C f
    · have misses (v : V) : s(x, v) ≠ s(a, b) :=
        fun eq => (Sym2.eq_iff.mp eq).elim (fun h => xa h.1) (fun h => xb h.1)
      simp [localBit, edgeBit, xa, xb, misses]

private noncomputable def cochain (a b : V) (C : X.ConeBlock) : Cochain V where
  value x y := X.localBit a b C x y + X.localBit a b C y x
  symm _ _ := add_comm _ _
  diag _ := add_self_modTwo _

private theorem cochain_closed (a b : V) (ne : a ≠ b) (C : X.ConeBlock) :
    X.Closed (X.cochain a b C) := by
  intro x y z f
  have hx := X.localBit_triangle a b ne C f
  have hy := X.localBit_triangle a b ne C (X.rotate f)
  have hz := X.localBit_triangle a b ne C (X.rotate (X.rotate f))
  have f1 : X.classBit C (X.ordered (X.rotate f)) = X.classBit C (X.ordered f) := by
    change X.classBit C (X.rotateFace (X.ordered f)) = X.classBit C (X.ordered f)
    unfold classBit
    rw [X.cone_rotate]
  have f2 : X.classBit C (X.ordered (X.rotate (X.rotate f))) = X.classBit C (X.ordered f) := by
    change X.classBit C (X.rotateFace (X.rotateFace (X.ordered f))) = X.classBit C (X.ordered f)
    unfold classBit
    rw [X.cone_rotate, X.cone_rotate]
  rw [f1, edgeBit_symm a b y x] at hy
  rw [f2, edgeBit_symm a b z x, edgeBit_symm a b z y] at hz
  let w := X.cochain a b C
  have zero : w.value x y + w.value y z + w.value x z = 0 := by
    calc
      _ = (X.localBit a b C x y + X.localBit a b C x z) +
          (X.localBit a b C y z + X.localBit a b C y x) +
          (X.localBit a b C z x + X.localBit a b C z y) := by dsimp [w, cochain]; abel
      _ = ((edgeBit a b x y + edgeBit a b x z) +
          (edgeBit a b y z + edgeBit a b x y) +
          (edgeBit a b x z + edgeBit a b y z)) * X.classBit C (X.ordered f) := by
        simp only [hx, hy, hz, add_mul]
      _ = 0 := by
        have sum : ((edgeBit a b x y + edgeBit a b x z) +
            (edgeBit a b y z + edgeBit a b x y) +
            (edgeBit a b x z + edgeBit a b y z)) = 0 := by
          calc
            _ = (edgeBit a b x y + edgeBit a b x y) +
                (edgeBit a b x z + edgeBit a b x z) + (edgeBit a b y z + edgeBit a b y z) := by abel
            _ = 0 := by simp [add_self_modTwo]
        rw [sum, zero_mul]
  exact (add_eq_iff_eq_add.mp zero).trans (add_zero _)

theorem sideEdge_rep (e : X.SideEdge) : ∃ (x y : V) (adj : X.graph.Adj x y), X.sideEdge adj = e := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.inductionOn with
  | hf x y => exact ⟨x, y, X.graph.mem_edgeSet.mp hs, rfl⟩

open Classical in
/-- The indicator of a chosen incidence is a coboundary on the incidence
graph. The construction also works for a pair that is not incident. -/
theorem exists_cone_incidence_potential (exactness : X.Exact) (e₀ : X.SideEdge) (C : X.ConeBlock) :
    ∃ (u : X.SideEdge → ZMod 2) (v : X.ConeBlock → ZMod 2),
      ∀ e c, X.ConeIncident c e → u e + v c = if e = e₀ ∧ c = C then 1 else 0 := by
  obtain ⟨a, b, ab, rfl⟩ := X.sideEdge_rep e₀
  let E := X.sideEdge ab
  let p := X.localBit a b C
  obtain ⟨f, integrate⟩ := exactness _ (X.cochain_closed a b ab.ne C)
  let atOriented (x y : V) := f x + p x y
  have symm {x y : V} (adj : X.graph.Adj x y) : atOriented x y = atOriented y x := by
    have eq := integrate adj
    change f x + f y = p x y + p y x at eq
    change f x + p x y = f y + p y x
    rw [add_eq_iff_eq_add.mp eq]
    calc
      _ = f y + p y x + (p x y + p x y) := by abel
      _ = _ := by simp [add_self_modTwo]
  choose x y adj represents using X.sideEdge_rep
  let read (e : X.SideEdge) := atOriented (x e) (y e)
  have readAt {v w : V} (edge : X.graph.Adj v w) : read (X.sideEdge edge) = atOriented v w := by
    let e := X.sideEdge edge
    have eq := congrArg Subtype.val (represents e)
    rcases Sym2.eq_iff.mp eq with ⟨atV, atW⟩ | ⟨atW, atV⟩
    · change atOriented (x e) (y e) = _
      rw [atV, atW]
    · change atOriented (x e) (y e) = _
      rw [atW, atV, symm edge.symm]
  let joint (e : X.SideEdge) (t : X.OrderedFace) :=
    read e + (if e = E then 1 else 0) * X.classBit C t
  have bitEq {x y : V} (adj : X.graph.Adj x y) :
      (if X.sideEdge adj = E then (1 : ZMod 2) else 0) = edgeBit a b x y := by
    have eq : X.sideEdge adj = E ↔ s(x, y) = s(a, b) := ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    simp only [edgeBit, eq]
  have onTwo {x y z : V} (face : X.face x y z) :
      joint (X.sideEdge (X.side face)) (X.ordered face) =
      joint (X.sideEdge (X.side (X.rotate (X.rotate face))).symm) (X.ordered face) := by
    dsimp only [joint]
    rw [readAt, readAt, bitEq, bitEq]
    change (f x + p x y) + edgeBit a b x y * X.classBit C (X.ordered face) =
      (f x + p x z) + edgeBit a b x z * X.classBit C (X.ordered face)
    have eq := add_eq_iff_eq_add.mp (X.localBit_triangle a b ab.ne C face)
    change p x y = _ at eq
    rw [eq, add_mul]
    calc
      _ = (f x + p x z) + edgeBit a b x z * X.classBit C (X.ordered face) +
          (edgeBit a b x y * X.classBit C (X.ordered face) +
            edgeBit a b x y * X.classBit C (X.ordered face)) := by abel
      _ = _ := by simp [add_self_modTwo]
  have jointClass (e : X.SideEdge) (t t' : X.OrderedFace) (same : X.cone t = X.cone t') :
      joint e t = joint e t' := by simp [joint, classBit, same]
  let val (t : X.OrderedFace) := joint (X.sideEdge (X.side t.property)) t
  have bySide (e : X.SideEdge) (t : X.OrderedFace) (hit : X.OnFace e t) : val t = joint e t := by
    let side₁ := X.sideEdge (X.side t.property)
    let side₂ := X.sideEdge (X.side (X.rotate t.property))
    let side₃ := X.sideEdge (X.side (X.rotate (X.rotate t.property)))
    have next : joint side₁ t = joint side₂ t := by
      have eq : joint side₂ (X.rotateFace t) =
          joint (X.sideEdge (X.side t.property).symm) (X.rotateFace t) :=
        onTwo (X.rotate t.property)
      rw [X.sideEdge_symm (X.side t.property)] at eq
      exact (jointClass side₁ _ _ (X.cone_rotate t).symm).trans
        (eq.symm.trans (jointClass side₂ _ _ (X.cone_rotate t)))
    have last : joint side₁ t = joint side₃ t := by
      have eq := onTwo t.property
      rw [X.sideEdge_symm (X.side (X.rotate (X.rotate t.property)))] at eq
      exact eq
    rcases hit with first | second | third
    · exact congrArg (fun e => joint e t) (show side₁ = e from Subtype.ext first.symm)
    · exact next.trans (congrArg (fun e => joint e t) (show side₂ = e from Subtype.ext second.symm))
    · exact last.trans (congrArg (fun e => joint e t) (show side₃ = e from Subtype.ext third.symm))
  have sameOn (e : X.SideEdge) {t t' : X.OrderedFace} (first : X.OnFace e t) (second : X.OnFace e t')
      (same : X.cone t = X.cone t') : val t = val t' :=
    (bySide e t first).trans ((jointClass e t t' same).trans (bySide e t' second).symm)
  have respects (t t' : X.OrderedFace) (h : Relation.EqvGen X.ConeStep t t') : val t = val t' := by
    induction h with
    | rel t t' step =>
      cases step with
      | rotate t =>
        exact sameOn (X.sideEdge (X.side (X.rotate t.property))) (Or.inr (Or.inl rfl)) (Or.inl rfl)
          (X.cone_rotate t).symm
      | swap t =>
        exact sameOn (X.sideEdge (X.side t.property)) (Or.inl rfl) (Or.inl Sym2.eq_swap)
          (X.cone_swap t).symm
      | fan u v reach =>
        exact sameOn (X.sideEdge (X.side u)) (Or.inl rfl) (Or.inl rfl) (X.cone_of_linkAway u v reach)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  let readBlock : X.ConeBlock → ZMod 2 := Quotient.lift val respects
  refine ⟨read, readBlock, fun e c edge => ?_⟩
  obtain ⟨t, rfl, hit⟩ := edge
  change read e + val t = _
  rw [bySide e t hit]
  unfold joint classBit
  rw [← add_assoc, add_self_modTwo, zero_add]
  by_cases ee : e = E <;> by_cases tc : X.cone t = C <;> simp [ee, tc, E]

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.exists_cone_incidence_potential
