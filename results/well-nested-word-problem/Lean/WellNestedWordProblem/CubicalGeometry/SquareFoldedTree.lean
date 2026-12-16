import WellNestedWordProblem.CubicalGeometry.SheetPathDetection
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! A quotient by connected fibres is a tree if each square folds
along a parallel pair of edges. A closed flip reading detects
any putative path around one edge of the quotient. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open SimpleGraph
noncomputable section

variable {V Y : Type}

theorem tree_of_folded_squares (B : Graded V) (E : SimpleGraph Y) (proj : V→Y)
    (onto : Function.Surjective proj) (connected : E.Connected)
    (fibres : ∀ y,(B.walkGraph.induce {v | proj v=y}).Preconnected)
    (lifts : ∀ {a b},E.Adj a b → ∃ x y,B.edge x y ∧ proj x=a ∧ proj y=b)
    (folds : ∀ {a b c d},B.edge a b → B.edge b d → B.edge a c → B.edge c d →
      b≠c → a≠d → (proj a=proj b ∧ proj c=proj d) ∨ (proj a=proj c ∧ proj b=proj d)) :
    E.IsTree := by
  classical
  refine ⟨connected,isAcyclic_iff_forall_isBridge.mpr ?_⟩
  intro e chosen
  induction e using Sym2.inductionOn with
  | hf a b =>
    have ab : E.Adj a b := chosen
    let flip : Equiv.Perm Bool := Equiv.swap false true
    let label (x y : V) : Equiv.Perm Bool := if s(proj x,proj y)=s(a,b) then flip else 1
    have sameLabel {x y : V} (same : proj x=proj y) : label x y=1 := by
      have notSame : s(proj x,proj y)≠s(a,b) := by
        intro eq
        have input : s(proj x,proj y)∈E.edgeSet := eq.symm ▸ chosen
        exact (show E.Adj (proj x) (proj y) from input).ne same
      exact ite_eq_right notSame
    have closed : Closed B label := by
      constructor
      · intro x y _
        have same : s(proj y,proj x)=s(proj x,proj y) := Sym2.eq_swap
        unfold label
        rw [same]
        split <;> simp [flip]
      · intro x y u v xy yv xu uv apart far
        rcases folds xy yv xu uv apart far with ⟨left,right⟩ | ⟨left,right⟩
        · rw [sameLabel left,sameLabel right,one_mul,mul_one]
          simp only [label,←left,←right]
        · rw [sameLabel left,sameLabel right,mul_one,one_mul]
          simp only [label,←left,←right]
    have fibreConstant (z : Y) {u v : V} (hu : proj u=z) (hv : proj v=z) :
        potential B label u=potential B label v := by
      let S := {w : V | proj w=z}
      have along (x y : S) (path : (B.walkGraph.induce S).Walk x y) :
          potential B label x.val=potential B label y.val := by
        induction path with
        | nil => rfl
        | @cons u w v first _ later =>
          have edge : B.edge u.val w.val := first
          have read := integrate B label closed edge
          rw [sameLabel (u.property.trans w.property.symm),mul_one] at read
          exact read.trans later
      exact along ⟨u,hu⟩ ⟨v,hv⟩ ((fibres z ⟨u,hu⟩ ⟨v,hv⟩).some)
    let value (z : Y) := potential B label (onto z).choose
    have valueAt (v : V) : value (proj v)=potential B label v :=
      fibreConstant (proj v) (onto (proj v)).choose_spec rfl
    have read (x y : Y) (xy : E.Adj x y) :
        value x*(if s(x,y)=s(a,b) then flip else 1)=value y := by
      obtain ⟨u,v,step,atU,atV⟩ := lifts xy
      have reads := integrate B label closed step
      rw [←atU,←atV,valueAt,valueAt]
      exact reads
    let F := E.deleteEdges {s(a,b)}
    have noJump {x y : Y} (walk : F.Walk x y) : value x=value y := by
      induction walk with
      | nil => rfl
      | @cons x z y xz _ ih =>
        obtain ⟨edge,avoids⟩ := deleteEdges_adj.mp xz
        have same := read x z edge
        rw [ite_eq_right (fun eq=>avoids (Set.mem_singleton_iff.mpr eq)),mul_one] at same
        exact same.trans ih
    apply isBridge_iff.mpr
    intro travelled
    have step := read a b ab
    rw [ite_eq_left rfl] at step
    have jump := noJump travelled.some
    have one : flip=1 := mul_left_cancel (step.trans (jump.symm.trans (mul_one _).symm))
    have bad := congrArg (fun g : Equiv.Perm Bool=>g false) one
    simp [flip] at bad

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.tree_of_folded_squares
