import WNNormalPatternVertexLink

/-! A normal component covering a vertex link has the same positive
multiplicity over every direction in that link component. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Set SimpleGraph WNExternal.OpenAI.Polyhedron

section GraphCover

variable {U W : Type*} {D : SimpleGraph U} {L : SimpleGraph W}
variable (f : D →g L)
variable (localBijective : ∀ a : U, Function.Bijective
  (fun b : D.neighborSet a => (⟨f b.val,f.map_rel b.property⟩ : L.neighborSet (f a))))

include localBijective in
private theorem existsUnique_adjacent_lift {u w : W} (edge : L.Adj u w) (a : {t // f t = u}) :
    ∃! b : {t // f t = w}, D.Adj a.val b.val := by
  let target : L.neighborSet (f a.val) := ⟨w,a.property.symm ▸ edge⟩
  obtain ⟨b, eq⟩ := (localBijective a.val).2 target
  let lift : {t // f t = w} := ⟨b.val,congrArg Subtype.val eq⟩
  refine ⟨lift,b.property,fun q hq => Subtype.ext ?_⟩
  have same : (⟨q.val,hq⟩ : D.neighborSet a.val) = b := (localBijective a.val).1
    ((Subtype.ext q.property).trans eq.symm)
  exact congrArg (fun t : D.neighborSet a.val => t.val) same

private noncomputable def edgeFiberEquiv {u w : W} (edge : L.Adj u w) :
    {t // f t = u} ≃ {t // f t = w} where
  toFun a := (existsUnique_adjacent_lift f localBijective edge a).choose
  invFun b := (existsUnique_adjacent_lift f localBijective edge.symm b).choose
  left_inv a := ((existsUnique_adjacent_lift f localBijective edge.symm _).choose_spec.2 a
    (existsUnique_adjacent_lift f localBijective edge a).choose_spec.1.symm).symm
  right_inv b := ((existsUnique_adjacent_lift f localBijective edge _).choose_spec.2 b
    (existsUnique_adjacent_lift f localBijective edge.symm b).choose_spec.1.symm).symm

include localBijective in
private theorem card_fiber_eq_of_reachable {u w : W} (reach : L.Reachable u w) :
    Nat.card {t // f t = u} = Nat.card {t // f t = w} := by
  obtain ⟨walk⟩ := reach
  induction walk with
  | nil => rfl
  | cons edge _ ih => exact (Nat.card_congr (edgeFiberEquiv f localBijective edge)).trans ih

end GraphCover

namespace NormalType

variable {V G A P : Type*} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable (s : NormalType (LiftIncidence v A) P) [Finite P]
variable {root : P} {x : V × A}
variable (atCorner : ∀ q, s.arcGraph.Reachable root q → (s.edge q).HasVertex x)

/-- All the directions in the image link component have the same positive
number of preimages, and no other direction has a preimage. -/
theorem componentToLink_multiplicity (q : s.ArcComponent root) :
    let C := (LiftedCell.linkGraph v x).connectedComponentMk (s.componentToLink atCorner q)
    ∃ n : ℕ, 0 < n ∧ ∀ e : LiftedCell.LinkVertex v x,
      Nat.card {p : s.ArcComponent root // s.componentToLink atCorner p = e} =
        (open Classical in if e ∈ C.supp then n else 0) := by
  classical
  let f := s.componentToLink atCorner
  let C := (LiftedCell.linkGraph v x).connectedComponentMk (f q)
  let M := {p : s.ArcComponent root // f p = f q}
  let _ : Nonempty M := ⟨⟨q,rfl⟩⟩
  refine ⟨Nat.card M,Nat.card_pos,fun e => ?_⟩
  change Nat.card {p : s.ArcComponent root // f p = e} =
    if e ∈ C.supp then Nat.card M else 0
  by_cases he : e ∈ C.supp
  · have reach : (LiftedCell.linkGraph v x).Reachable e (f q) :=
      ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp he)
    rw [ite_eq_left he]
    exact card_fiber_eq_of_reachable f (s.componentToLink_neighbors_bijective atCorner) reach
  · have none : IsEmpty {p : s.ArcComponent root // f p = e} := ⟨fun p => by
      have image : e ∈ Set.range f := ⟨p.val,p.property⟩
      rw [s.componentToLink_range atCorner q] at image
      exact he (ConnectedComponent.eq.mpr image.symm)⟩
    rw [ite_eq_right he, Nat.card_of_isEmpty]

end NormalType

end WellNestedWordProblem.Geometry.NormalPattern

#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.componentToLink_multiplicity
