import WellNestedWordProblem.RelativeSurfaceMaps.ForestComponents
import WellNestedWordProblem.RelativeSurfaceMaps.GraphCover
import Mathlib.Algebra.Group.Action.Prod

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open Function
variable {G Ω V:Type} [Group G] [MulAction G Ω] [MulAction G V]
variable (T:SimpleGraph V) (F:Ω→SimpleGraph V)

def sheetGraph:SimpleGraph (Ω×V) where
  Adj x y:=x.1=y.1 ∧ (F x.1).Adj x.2 y.2
  symm:=⟨by rintro ⟨r,x⟩ ⟨s,y⟩ ⟨rfl,edge⟩;exact ⟨rfl,edge.symm⟩⟩
  loopless:=⟨fun u h=>(F u.1).loopless.irrefl _ h.2⟩

theorem stays_on_sheet {x y:Ω×V} (path:(sheetGraph F).Reachable x y):x.1=y.1:=by
  obtain ⟨p⟩:=path
  induction p with
  | nil=>rfl
  | cons h p ih=>exact h.1.trans ih

theorem connected_sheet_tree (tree:T.IsTree) (sub:∀s,F s≤T) (c:(sheetGraph F).ConnectedComponent):c.toSimpleGraph.IsTree:=by
  let incl:c.toSimpleGraph→g T:={
    toFun:=fun v=>v.val.2
    map_rel':=fun {u _} h=>sub u.val.1 h.2}
  refine ⟨c.connected_toSimpleGraph,tree.isAcyclic.comap incl ?_⟩
  intro x y eq
  have path:(sheetGraph F).Reachable x.val y.val:=SimpleGraph.ConnectedComponent.exact (x.property.trans y.property.symm)
  exact Subtype.ext (Prod.ext (stays_on_sheet F path) eq)

/-- A finite sheet action gives finitely many orbits of lifted
vertices whenever the underlying vertex action is cocompact. -/
theorem finite_lifted_orbits [Finite Ω] [Finite (MulAction.orbitRel.Quotient G V)]:
    Finite (MulAction.orbitRel.Quotient G (Ω×V)):=by
  let I:=MulAction.orbitRel.Quotient G V
  obtain ⟨o,_,all⟩:=WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut.orbit_places (K:=G) (Z:=V)
  let index (q:Ω×I):MulAction.orbitRel.Quotient G (Ω×V):=⟦(q.1,o q.2)⟧
  apply Finite.of_surjective index
  intro k
  induction k using Quotient.inductionOn with | _ p=>
    obtain ⟨i,g,eq⟩:=all p.2
    refine ⟨(g⁻¹•p.1,i),Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g⁻¹,?_⟩))⟩
    apply Prod.ext
    · rfl
    change g⁻¹•p.2=o i
    rw [←eq,inv_smul_smul]

theorem preserves_sheets (move:∀(g:G) (s:Ω) {v w:V},(F s).Adj v w→(F (g•s)).Adj (g•v) (g•w)):
    WNPlane.TreeAction.Preserves G (sheetGraph F):=by
  rintro g ⟨r,x⟩ ⟨s,y⟩ ⟨h,e⟩
  change r=s at h
  subst s
  exact ⟨rfl,move _ _ e⟩

/-- Each connected piece of an equivariant system of finite-sheet
partial matchings inherits the full stabilizers of its lifted vertices
and has finite vertex quotient. -/
theorem component_action [Finite Ω] [Finite (MulAction.orbitRel.Quotient G V)] (tree:T.IsTree) (sub:∀s,F s≤T)
    (move:∀(g:G) (s:Ω) {v w:V},(F s).Adj v w→(F (g•s)).Adj (g•v) (g•w)) (c:(sheetGraph F).ConnectedComponent):
    let _:=partAction (sheetGraph F) (preserves_sheets F move)
    let K:=MulAction.stabilizer G c
    c.toSimpleGraph.IsTree ∧ ∃inst:MulAction K c, let _:=inst
      Finite (MulAction.orbitRel.Quotient K c) ∧ WNPlane.TreeAction.Preserves K c.toSimpleGraph ∧
      ∀v:c,(MulAction.stabilizer K v).map K.subtype=MulAction.stabilizer G v.val:=by
  let _:=partAction (sheetGraph F) (preserves_sheets F move)
  let _:=finite_lifted_orbits (G:=G) (V:=V) (Ω:=Ω)
  obtain ⟨inst,fix,⟨inject⟩,pres⟩:=full_vertex_groups (sheetGraph F) (preserves_sheets F move) c
  exact ⟨connected_sheet_tree T F tree sub c,inst,Finite.of_injective _ inject.injective,pres,fix⟩

#print axioms component_action
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
