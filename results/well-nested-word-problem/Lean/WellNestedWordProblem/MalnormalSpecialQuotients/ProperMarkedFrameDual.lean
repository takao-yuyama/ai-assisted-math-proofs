import WNGeometryFiniteFrameSlice
import WellNestedWordProblem.MalnormalSpecialQuotients.FramedWallProperness
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformJoinedHalfspaces

/-! Proper separation survives the marked-frame construction.
The resulting principal dual contains the distinguished indexed
walls as distinct unoriented cuts. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Q W I T : Type} [GroupLaw G] [Group Q] [Finite Q] [MulAction G W] {ev : T→G}

local instance instMulAction_wNMSQTProperMarkedFrameDual : MulAction G G where
  smul := (· * ·)
  one_smul := one_mul
  mul_smul := mul_assoc

variable (side : W → G → Bool) (anchor : I → G) (tag : I → Option W) (slot : Q → I)

set_option maxHeartbeats 1000000 in
theorem proper_dual_for_marked_frames
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (natural : ∀ (g : G) w x,side (g • w) (g*x)=side w x)
    (oldFinite : ∀ x y : G,(physicalSeparators side x y).Finite)
    (oldProper : ∀ R, {g : G | (physicalSeparators side 1 g).ncard≤R}.Finite)
    (reps : List W) (covers : ∀ w : W,∃ u∈reps,∃ g : G,w=g • u)
    (qc : ∀ w∈reps,∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G w : Set G) R)
    (anchorOne : anchor (slot 1)=1) (untagged : tag (slot 1)=none)
    (onto : Function.Surjective slot)
    (allTagged : ∀ w : W,∃ (i : I) (g : G) (z : W),tag i=some z ∧ g • z=w)
    (plain : ∀ i : I,∃ j : I,anchor j=anchor i ∧ tag j=none) :
    letI := WNPlane.projectLaw (G×Q)
    let read : (W×Q) → (G×Q) → Bool := framedWallSide (G:=G) side anchor tag slot
    let trace (w : W) : Set (G×Q) := {g | read (w,1) g=true}
    ∃ seeds : List (Set (G×Q)),∃ _ : Discrete seeds,
      Nonempty (LocalFamily seeds) ∧ (∀ c : Finset (Orientation seeds), Good c → Finite (stabilizer c)) ∧
      (∀ w : W,trace w∈orbits seeds) ∧
      ∀ {w v : W},w≠v → trace w≠trace v ∧ trace w≠(trace v)ᶜ := by
  let law := WNPlane.projectLaw (G×Q)
  let _ : GroupLaw (G×Q) := law
  let gr : Group (G×Q) := @Electric.Combing.toGroup (G×Q) law
  let _ : Group (G×Q) := gr
  let _ : Monoid (G×Q) := gr.toMonoid
  let _ : @MulAction (G×Q) (W×Q) gr.toMonoid :=
    { smul := fun g w=>(g.1 • w.1,g.2*w.2)
      one_smul := fun w=>Prod.ext (one_smul G w.1) (one_mul w.2)
      mul_smul := fun g h w=>Prod.ext (mul_smul g.1 h.1 w.1) (mul_assoc g.2 h.2 w.2) }
  let _ : @MulAction (G×Q) (G×Q) gr.toMonoid :=
    { smul := (· * ·), one_smul := one_mul, mul_smul := mul_assoc }
  let o : G×Q := 1
  let n := finiteFrameMarking (Q:=Q) m
  let read : (W×Q) → (G×Q) → Bool := framedWallSide (G:=G) side anchor tag slot
  let rep : List (W×Q) := reps.map (fun w=>(w,1))
  let seeds := rep.map (pulledSide (G:=G×Q) read o)
  have finite (x y : G×Q) : (physicalSeparators read x y).Finite :=
    framed_wall_separators_finite side anchor tag slot oldFinite _ _
  have move (g : G×Q) w x : read (g • w) (g • x)=read w x :=
    framed_wall_side_equivariant side anchor tag slot natural _ _ _
  have bank (w : W×Q) : ∃ u∈rep,∃ g : G×Q,w=g • u := by
    obtain ⟨u,hu,g,hit⟩ := covers w.1
    exact ⟨(u,1),List.mem_map_of_mem hu,(g,w.2),Prod.ext hit (mul_one _).symm⟩
  have stabilizers (w : W×Q) (inside : w∈rep) :
      ∃ R,SetConvex (wordDistance n) (MulAction.stabilizer (G×Q) w : Set (G×Q)) R := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp inside
    obtain ⟨B,hB⟩ := qc a ha
    refine ⟨B,?_⟩
    have eq : (MulAction.stabilizer (G×Q) (a,(1 : Q)) : Set (G×Q))=
        {x | x.1∈MulAction.stabilizer G a ∧ x.2=1} := by
      ext x
      change (x.1 • a,x.2*1)=(a,1) ↔ x.1 • a=a ∧ x.2=1
      simp only [Prod.mk.injEq,mul_one]
    rw [eq]
    exact finite_frame_quasiconvex_slice m hB 1
  have disc := equivariant_wall_orbits_yield_discrete_seeds (G:=G×Q) read o rep move finite
  have hypN := finite_frame_hyperbolicity (Q:=Q) m C hyp
  obtain ⟨R,qSides⟩ := all_seed_sides_quasiconvex_of_wall_stabilizers n read o move rep (C+2) hypN stabilizers finite
  obtain ⟨B,count⟩ := physical_wall_count_le_principal_wall_count (G:=G×Q) read o rep bank move finite
  have proper (R : ℕ) : {g : G×Q | principalWallDistance seeds 1 g≤R}.Finite := by
    apply (framed_physical_separation_proper side anchor tag slot natural oldFinite oldProper anchorOne untagged
      (B*(2*R))).subset
    intro g distance
    have near := (count 1 g).trans (Nat.mul_le_mul_left B (Nat.mul_le_mul_left 2 distance))
    change (physicalSeparators read 1 g).ncard≤B*(2*R)
    simpa only [one_mul,mul_one] using (show (physicalSeparators read ((1 : G×Q)*1) (g*1)).ncard≤B*(2*R) from near)
  obtain ⟨family,stabs⟩ := proper_cocompact_principal_wall_family seeds n (C+2) R hypN disc proper qSides
  refine ⟨seeds,disc,family,stabs,fun w=>?_,?_⟩
  · have present := pulled_side_occurs_in_seed_orbits (G:=G×Q) read o rep bank move (w,1)
    convert present using 1
    ext g
    change read (w,1) g=true ↔ read (w,1) (g*1)=true
    rw [mul_one]
  · intro w v different
    obtain ⟨⟨x,neq⟩,⟨y,eq⟩⟩ :=
      framed_distinguished_wall_partitions_are_distinct side anchor tag slot onto allTagged plain different
    constructor
    · intro sides
      have yes := Set.ext_iff.mp sides x
      change read (w,1) x=true ↔ read (v,1) x=true at yes
      change read (w,1) x≠read (v,1) x at neq
      exact neq (Bool.eq_iff_iff.mpr yes)
    · intro sides
      have yes := Set.ext_iff.mp sides y
      change read (w,1) y=true ↔ ¬read (v,1) y=true at yes
      change read (w,1) y=read (v,1) y at eq
      rw [eq] at yes
      exact (iff_not_self yes).elim

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.proper_dual_for_marked_frames
