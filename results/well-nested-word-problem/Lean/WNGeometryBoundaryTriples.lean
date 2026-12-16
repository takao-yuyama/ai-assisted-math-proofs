import WNGeometrySchreierTests
import WNGeometryBoundaryHalfspaces

/-! Two of three pairwise different boundary points miss any sufficiently
deep individual cone. Hence a long translation places a majority on the
side seen by its own direction, uniformly for minimal coset representatives. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

structure Triple (X:Type) where
  a:X
  b:X
  c:X
  ab:a≠b
  ac:a≠c
  bc:b≠c

def Triple.two {X:Type} (t:Triple X) (f:X→Prop) :=
  (f t.a ∧ f t.b) ∨ (f t.a ∧ f t.c) ∨ (f t.b ∧ f t.c)

theorem Triple.mono {X:Type} (t:Triple X) {f g:X→Prop} (sub:∀x,f x → g x) (h:t.two f) : t.two g := by
  rcases h with h|h|h
  · exact Or.inl ⟨sub _ h.1,sub _ h.2⟩
  · exact Or.inr (Or.inl ⟨sub _ h.1,sub _ h.2⟩)
  · exact Or.inr (Or.inr ⟨sub _ h.1,sub _ h.2⟩)

theorem Triple.not_two {X:Type} (t:Triple X) (f:X→Prop) : ¬t.two f ↔ t.two (fun x=>¬f x) := by
  classical
  by_cases a:f t.a <;> by_cases b:f t.b <;> by_cases c:f t.c <;> simp [Triple.two,a,b,c]

private theorem close_rev {V:Type} {D:Distance V} {o:V} {p q:Boundary D o} {k:Nat} (h:Close p q k) : Close q p k := by
  obtain ⟨n,far⟩ := h
  refine ⟨n,fun i j hi hj=>?_⟩; have f := far j i hj hi
  unfold SequenceBoundary.Deep at f ⊢; rw [D.symm]; omega

theorem triple_separates (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (t:Triple (Boundary (wordDistance m) (1:G))) :
    ∃k:Nat,∀z,t.two (fun w=>¬Close z w k) := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  let _ : T2Space X := hausdorff_boundary m C hyp
  have sparse (x y:X) (ne:x≠y) : ∃k:Nat,¬Close x y k := by
    obtain ⟨k,notY⟩ := (isClosed_singleton.isOpen_compl (s:=({y}:Set X))) x ne
    exact ⟨k,fun close=>notY y close rfl⟩
  obtain ⟨r,ab⟩ := sparse _ _ t.ab; obtain ⟨s,ac⟩ := sparse _ _ t.ac; obtain ⟨u,bc⟩ := sparse _ _ t.bc
  let j:=max r (max s u); let k:=j+C
  refine ⟨k,?_⟩; intro z
  apply (t.not_two (fun w=>Close z w k)).mp
  rintro (bad|bad|bad)
  · exact ab (both_mono (Nat.le_max_left ..) (both_comp C hyp 1 j (close_rev bad.1) bad.2))
  · exact ac (both_mono ((Nat.le_max_left s u).trans (Nat.le_max_right ..)) (both_comp C hyp 1 j (close_rev bad.1) bad.2))
  · exact bc (both_mono ((Nat.le_max_right s u).trans (Nat.le_max_right ..)) (both_comp C hyp 1 j (close_rev bad.1) bad.2))

theorem triple_direction (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {p q:Boundary (wordDistance m) (1:G)} (S:BoundarySides p q) (t:Triple (Boundary (wordDistance m) (1:G)))
    (σ:G→Boundary (wordDistance m) (1:G)) (Q:Nat)
    (tracks:∀x,(wordDistance m).d x ((repr (σ x)).pt ((wordDistance m).d 1 x))≤Q)
    {D:Set _} (compact:IsCompact D) (inside:D⊆({p,q}:Set _)ᶜ) :
    ∃L:Nat,∀g:G,L≤(wordDistance m).d 1 g → σ g∈D →
       (t.two (fun w=>(boundaryAction m C hyp g) w∈S.left) ↔ σ g∈S.left) := by
  let O:=wordDistance m
  obtain ⟨j,agree⟩ := Schreier.uniform_sides m C hyp S compact inside
  obtain ⟨k,rare⟩ := triple_separates m C hyp t
  refine ⟨j+(2*(k+2*C)+2*Q)+Q+2*C,?_⟩; intro g long inD
  have magEq : O.d 1 g⁻¹=O.d 1 g := by rw [←O.symm g 1]; simpa using (translated m g 1 g⁻¹).symm
  have hitp : O.d ((repr (σ g)).pt (O.d 1 g)) g≤Q := by rw [O.symm]; exact tracks g
  have hitq : O.d g⁻¹ ((repr (σ g⁻¹)).pt (O.d 1 g))≤Q := by rw [←magEq]; exact tracks g⁻¹
  have yes (w) (out:¬Close (σ g⁻¹) w k) :
      σ g∈S.left ↔ (boundaryAction m C hyp g) w∈S.left := agree _ inD _
    (direction_after_translation m C hyp (σ g) (σ g⁻¹) w g j k Q Q hitp hitq long out)
  by_cases side:σ g∈S.left
  · exact ⟨fun _=>side,fun _=>t.mono (fun w hw=>(yes w hw).mp side) (rare _)⟩
  · constructor
    · intro majority; exfalso
      exact ((t.not_two _).mpr (t.mono (fun w hw h=>side ((yes w hw).mpr h)) (rare _))) majority
    · exact fun h=>False.elim (side h)

#print axioms triple_direction
end WellNestedWordProblem.Geometry.RayBoundary
