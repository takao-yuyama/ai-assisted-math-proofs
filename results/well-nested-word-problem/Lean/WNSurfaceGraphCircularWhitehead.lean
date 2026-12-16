import WNSurfaceGraphRibbonFlags
import Mathlib.Logic.Equiv.Fin.Rotate
namespace WellNestedWordProblem.GraphPair.SplitPattern
open WellNestedWordProblem.SurfaceGraph.Ribbon
variable {S E T:Type} (B:SplitPattern S E T) {x:S→ℕ} (g:Gluing B.ordinary.table x)

abbrev Corner (x:S→ℕ) := Σ t,B.ordinary.Occupied x t
def cornerSite (q:B.Corner x) := B.turnVertex q.2
noncomputable def cornerDiagram : Turns (B.Corner x) (B.Edge x) :=
  ⟨B.ordinary.cycles g,fun t b=>B.turnDart g t.2 b,fun t=>B.consecutive g t.1 t.2⟩

abbrev AtCorner (v:B.V x) := {t:B.Corner x // B.cornerSite t=v}
abbrev AtGerm (v:B.V x) := {d:Darts (B.Edge x) // B.incident g d=v}

/-- A cyclic enumeration of the local multigraph, including parallel
turns. A one-germ loop is recorded twice at its two incident ends. -/
structure LinkCircle (v:B.V x) where
  length : ℕ
  positive : 0<length
  turns : Fin length ≃ B.AtCorner v
  germs : Fin length ≃ B.AtGerm g v
  direction : Fin length→Bool
  start : ∀i,(B.cornerDiagram g).dart (turns i).val (direction i)=(germs i).val
  finish : ∀i,(B.cornerDiagram g).dart (turns i).val (!(direction i))=(germs (finRotate _ i)).val

noncomputable def localOrient (circle:∀v,Nonempty (B.LinkCircle g v)) (q:B.Corner x) : Bool :=
  let c: B.LinkCircle g (B.cornerSite q):=(circle _).some
  c.direction (c.turns.symm ⟨q,rfl⟩)

private theorem all_sites {J D V:Type} (site:J→V) (where_:D→V) (f:J→D)
    (each:∀v,∃e:{j:J // site j=v} ≃ {d:D // where_ d=v},∀j,(e j).val=f j.val) : Function.Bijective f := by
  classical
  choose e ok using each
  let all:= (Equiv.sigmaFiberEquiv site).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv where_))
  have eq:(all:J→D)=f := funext (fun j=>ok (site j) ⟨j,rfl⟩)
  exact eq ▸ all.bijective

noncomputable def orientLinks (circle:∀v,Nonempty (B.LinkCircle g v)) : OrientedLinks (B.cornerDiagram g) where
  choose:=B.localOrient g circle
  first:=by
    apply all_sites B.cornerSite (B.incident g)
    intro v
    let c: B.LinkCircle g v:=(circle v).some
    refine ⟨c.turns.symm.trans c.germs,?_⟩
    rintro ⟨q,eq⟩; subst v
    exact (c.start (c.turns.symm ⟨q,rfl⟩)).symm.trans (by rw [c.turns.apply_symm_apply]; rfl)
  second:=by
    apply all_sites B.cornerSite (B.incident g)
    intro v
    let c: B.LinkCircle g v:=(circle v).some
    refine ⟨c.turns.symm.trans ((finRotate _).trans c.germs),?_⟩
    rintro ⟨q,eq⟩; subst v
    exact (c.finish (c.turns.symm ⟨q,rfl⟩)).symm.trans (by rw [c.turns.apply_symm_apply]; rfl)

#print axioms orientLinks
end WellNestedWordProblem.GraphPair.SplitPattern
