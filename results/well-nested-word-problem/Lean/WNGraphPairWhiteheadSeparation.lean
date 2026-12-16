import WNGraphPairPhysicalCharts

/-! A failed deletion test in a single Whitehead component gives a
partition with incident turns on both sides of the deleted dart. -/

namespace WellNestedWordProblem.GraphPair.LocalPiece

variable {T E : Type} {next : Equiv.Perm T} {dir : T → Direction E}

variable (P : Physical (next := next) (dir := dir))

def DeletionConnected : Prop :=
  ∀ (q : P.V) (color : P.V → Bool) (u v : P.V),
    P.component u = P.component q → P.component v = P.component q →
    u ≠ q → v ≠ q → color u ≠ color v →
    ∃ t, ∃ h : t ∈ P.used, P.component (P.endpoint t h true) = P.component q ∧
      P.endpoint t h false ≠ q ∧ P.endpoint t h true ≠ q ∧
      color (P.endpoint t h false) ≠ color (P.endpoint t h true)

/-- A cut is recorded by a two-colouring of the remaining darts. Both
colours occur on neighbours of the removed dart. -/
structure Cut (q : P.V) where
  side : P.V → Bool
  constant : ∀ t (h : t ∈ P.used), P.endpoint t h false ≠ q → P.endpoint t h true ≠ q →
    side (P.endpoint t h false) = side (P.endpoint t h true)
  arm : ∀ b : Bool, ∃ t, ∃ h : t ∈ P.used, ∃ d : Bool, P.endpoint t h d = q ∧
    P.endpoint t h (!d) ≠ q ∧ side (P.endpoint t h (!d)) = b

theorem turn_component (t : T) (h : t ∈ P.used) :
    P.component (P.endpoint t h true) = P.component (P.endpoint t h false) :=
  Quot.sound ⟨t,h,rfl,rfl⟩

private theorem cut_of_coloring (q : P.V) (color : P.V → Bool) (u v : P.V)
    (uq : P.component u = P.component q) (vq : P.component v = P.component q)
    (un : u ≠ q) (vn : v ≠ q) (diff : color u ≠ color v)
    (no_cross : ∀ t (h : t ∈ P.used), P.component (P.endpoint t h true) = P.component q →
      P.endpoint t h false ≠ q → P.endpoint t h true ≠ q →
      color (P.endpoint t h false) = color (P.endpoint t h true)) :
    Nonempty (P.Cut q) := by
  classical
  let c (x : P.V) := if P.component x = P.component q then color x else false
  have stays (t : T) (h : t ∈ P.used) (l : P.endpoint t h false ≠ q) (r : P.endpoint t h true ≠ q) :
      c (P.endpoint t h false) = c (P.endpoint t h true) := by
    have eq := P.turn_component t h
    by_cases ht : P.component (P.endpoint t h true) = P.component q
    · have hf := eq.symm.trans ht
      simpa [c,ht,hf] using no_cross t h ht l r
    · have hf : P.component (P.endpoint t h false) ≠ P.component q :=
        fun h => ht (eq.trans h)
      simp [c,ht,hf]
  refine ⟨⟨c,stays, fun b => ?_⟩⟩
  by_contra missing
  have adjacent_color (t : T) (h : t ∈ P.used) (d : Bool) (at_q : P.endpoint t h d = q)
      (away : P.endpoint t h (!d) ≠ q) : c (P.endpoint t h (!d)) = !b := by
    have ne : c (P.endpoint t h (!d)) ≠ b :=
      fun eq => missing ⟨t,h,d,at_q,away,eq⟩
    cases b <;> cases hb : c (P.endpoint t h (!d)) <;> simp_all
  let adjust (x : P.V) := if x = q then !b else c x
  have glue (t : T) (h : t ∈ P.used) :
      adjust (P.endpoint t h false) = adjust (P.endpoint t h true) := by
    by_cases hf : P.endpoint t h false = q <;> by_cases ht : P.endpoint t h true = q
    · simp [adjust,hf,ht]
    · have side : c (P.endpoint t h true) = !b := adjacent_color t h false hf ht
      simpa [adjust,hf,ht] using side.symm
    · have side : c (P.endpoint t h false) = !b := adjacent_color t h true ht hf
      simpa [adjust,hf,ht] using side
    · simpa [adjust,hf,ht] using stays t h hf ht
  let componentColor : P.Component → Bool := Quot.lift adjust (by
    rintro _ _ ⟨t,h,rfl,rfl⟩
    exact (glue t h).symm)
  have equal : adjust u = adjust v := congrArg componentColor (uq.trans vq.symm)
  exact diff (by simpa [adjust,c,un,vn,uq,vq] using equal)

theorem exists_cut (bad : ¬ P.DeletionConnected) : ∃ q, Nonempty (P.Cut q) := by
  classical
  unfold DeletionConnected at bad
  push Not at bad
  obtain ⟨q,color,u,v,uq,vq,un,vn,diff,stay⟩ := bad
  exact ⟨q,P.cut_of_coloring q color u v uq vq un vn diff stay⟩

end WellNestedWordProblem.GraphPair.LocalPiece

#print axioms WellNestedWordProblem.GraphPair.LocalPiece.exists_cut
