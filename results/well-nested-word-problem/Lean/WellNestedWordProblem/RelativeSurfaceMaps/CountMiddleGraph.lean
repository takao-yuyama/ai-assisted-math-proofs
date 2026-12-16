import WNGraphPairFoldedMaximum
import Mathlib.Data.Fintype.EquivFin

namespace WellNestedWordProblem.GraphPair.Whitehead.Displayed
open Function
variable {U S:Type} [Finite U] (c:U→S)

noncomputable abbrev number (s:S):=Nat.card {u:U // c u=s}
noncomputable def enumFiber (s:S):{u:U // c u=s}≃Fin (number c s):=
  Classical.choice (Finite.card_eq.mp (by simp [number]))
noncomputable def positions:U≃Vertices (number c):=(Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight (enumFiber c))

theorem position_type (u:U):(positions c u).1=c u:=rfl

noncomputable def slots (A:S→Type):(Σu:U,A (c u))≃Σs:S,Fin (number c s)×A s:=by
  let h:(Σu:U,A (c u))≃(Σv:Vertices (number c),A v.1):=
    Equiv.sigmaCongr (positions c) (fun _=>Equiv.refl _)
  exact h.trans {
    toFun p:=⟨p.1.1,p.1.2,p.2⟩
    invFun p:=⟨⟨p.1,p.2.1⟩,p.2.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl}

variable {I E:Type} {w:Multiword I E} [Fintype I] [Fintype E]
variable (f:U→IrredStars w)

/-- Feed a finite middle graph with actual typed vertices and matched
ports to the maximum. Each genuine directed edge is counted once at
its positive end. -/
theorem compare_folded (M:FoldedMaximum w) (d:ℕ) (positive:0<d)
    (bonds:∀i,Nonempty ((Σu:U,Fin ((system w).ordinary.table.outgoing (f u) i))≃(Σu:U,Fin ((system w).ordinary.table.incoming (f u) i))))
    (sheets:∀t,Nat.card (Σu:U,Fin ((system w).ordinary.table.turns (f u) t))=d):
    ((Nat.card (Σu:U,(system w).PositiveGerms (f u)):ℚ)-Nat.card U)/d≤
      ((Nat.card ((system w).MiddleEdge M.count):ℚ)-Nat.card (Vertices M.count))/M.degree:=by
  classical
  let x:=number f
  let g:Gluing (system w).ordinary.table x:=⟨fun i=>(slots f (fun s=>Fin ((system w).ordinary.table.outgoing s i))).symm.trans
    ((bonds i).some.trans (slots f (fun s=>Fin ((system w).ordinary.table.incoming s i))))⟩
  have degree (t):Nat.card ((system w).ordinary.Occupied x t)=d:=
    (Nat.card_congr ((system w).ordinary.incidencesEquivOccupied x t).symm).trans ((Nat.card_congr (slots f (fun s=>Fin ((system w).ordinary.table.turns s t))).symm).trans (sheets t))
  have edges:Nat.card ((system w).MiddleEdge x)=Nat.card (Σu:U,(system w).PositiveGerms (f u)):=
    Nat.card_congr (((system w).middleEdgesByStar x).trans (slots f (system w).PositiveGerms).symm)
  have point:Nat.card (Vertices x)=Nat.card U:=Nat.card_congr (positions f).symm
  simpa only [edges,point] using M.maximal x g d positive degree

#print axioms compare_folded
end WellNestedWordProblem.GraphPair.Whitehead.Displayed
