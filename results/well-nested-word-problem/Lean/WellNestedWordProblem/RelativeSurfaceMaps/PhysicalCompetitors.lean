import WNGraphPairPhysicalCharts
import WellNestedWordProblem.RelativeSurfaceMaps.MiddleGraphDiagram

namespace WellNestedWordProblem.GraphPair.LocalPiece
variable {T E:Type} {next:Equiv.Perm T} {dir:T→Direction E}
variable (P Q:Physical (next:=next) (dir:=dir)) (d:Direction E)

abbrev Germs:Type:={v:P.V // P.imageGerm v=d}
def incident (f:Active P.used) (atDir:turnGerm next dir f.val=d):P.Germs d:=
  ⟨P.owner f,(P.maps_to f).trans atDir⟩

/-- A physical edge identifies the upstairs germs in its fiber, and
each crossing of a labelled boundary edge is read on that same lift. -/
structure Splice where
  bijection:P.Germs d≃Q.Germs (opposite d)
  passes:∀f:Flag T,turnGerm next dir f=d→(f.1∈P.used ↔ (cross next f).1∈Q.used)
  lifted:∀(f:Active P.used)(atDir:turnGerm next dir f.val=d),
    (bijection (P.incident d f atDir)).val=Q.owner ⟨cross next f.val,(passes _ atDir).mp f.property⟩

theorem Splice.block_match (s:Splice P Q d) (A:P.Chart) (B:Q.Chart):BlockMatch A.piece d B.piece:=by
  refine ⟨s.passes,?_⟩
  intro f g hf hg af ag
  let u:Active P.used:=⟨f,af⟩
  let v:Active P.used:=⟨g,ag⟩
  let u':Active Q.used:=⟨cross next f,(s.passes _ hf).mp af⟩
  let v':Active Q.used:=⟨cross next g,(s.passes _ hg).mp ag⟩
  rw [A.same_owner u v,B.same_owner u' v']
  constructor
  · intro eq
    have ports:P.incident d u hf=P.incident d v hg:=Subtype.ext eq
    exact (s.lifted u hf).symm.trans ((congrArg (fun i=>(s.bijection i).val) ports).trans (s.lifted v hg))
  · intro eq
    have ports:s.bijection (P.incident d u hf)=s.bijection (P.incident d v hg):=
      Subtype.ext ((s.lifted u hf).trans (eq.trans (s.lifted v hg).symm))
    exact congrArg Subtype.val (s.bijection.injective ports)

end WellNestedWordProblem.GraphPair.LocalPiece

namespace WellNestedWordProblem.GraphPair.Whitehead.Displayed
variable {I E U:Type} {w:Multiword I E}
variable (P:U→LocalPiece (turnGerm (cyclicNext w) (cyclicDir w)))

def occupied (u:U) (e:E) (b:Bool):Prop:=
  ∃t,(t∈(P u).used ∧ cyclicDir w t=(e,b)) ∨ (cyclicNext w t∈(P u).used ∧ opposite (cyclicDir w t)=(e,b))

/-- Read the finite graph itself as an admissible competitor. All
hypotheses refer to physical turns, incidence, and local Whitehead
graphs. Neither catalogue stars nor an integer gluing are inputs. -/
theorem compare_physical [Fintype I] [Fintype E] [Finite U] (M:FoldedMaximum w) (F:Type)
    (uncut:∀u,(P u).Uncut) (used:∀u,(P u).used.Nonempty)
    (outgoing:F≃Σu:U,{e:E // occupied P u e true})
    (crossing:∀e,{u:U // occupied P u e true}≃{u:U // occupied P u e false})
    (splice:∀e (u:{u:U // occupied P u e true}),LocalPiece.Splice (P u.val) (P ((crossing e) u).val) (e,true))
    (d:ℕ) (pos:0<d) (cover:∀t:Tag w,Nat.card {u:U // t∈(P u).used}=d):
    ((Nat.card F:ℚ)-Nat.card U)/d≤((Nat.card ((system w).MiddleEdge M.count):ℚ)-Nat.card (Vertices M.count))/M.degree:=by
  let code (u:U):LocalType w:=⟨(P u).chart.piece,(P u).chart.irreducible (uncut u),used u⟩
  apply compare_diagram code crossing _ M F outgoing d pos cover
  intro e u
  exact (splice e u).block_match _ _ _ (P u.val).chart (P ((crossing e) u).val).chart

#print axioms compare_physical
end WellNestedWordProblem.GraphPair.Whitehead.Displayed
