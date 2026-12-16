import WellNestedWordProblem.RelativeSurfaceMaps.GaugeOrbits
import WNGeometryRootedPaths

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre Function
attribute [local instance] WNPlane.projectInstance
variable {G V Ω:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)

@[instance_reducible] def vertexMulAction (a:Action G V t):MulAction G V where
  smul:=a.act
  one_smul:=a.unit
  mul_smul:=a.mul

noncomputable def vertexClasses (a:Action G V t):let _:=vertexMulAction a
    MulAction.orbitRel.Quotient G V≃Orbit a:=by
  let _:=vertexMulAction a
  let f:MulAction.orbitRel.Quotient G V→Orbit a:=Quotient.lift (orbitOf a) (by
    intro x y eq
    obtain ⟨g,move⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp eq)
    exact (Quotient.sound (show a.orbit.r y x from ⟨g,move⟩)).symm)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro p q
    induction p using Quotient.inductionOn with | _ x=>
      induction q using Quotient.inductionOn with | _ y=>
        intro eq
        obtain ⟨g,move⟩:=(Quotient.exact (show orbitOf a x=orbitOf a y from eq))
        exact (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,move⟩))).symm
  · intro q;induction q using Quotient.inductionOn with | _ v=>exact ⟨⟦v⟧,rfl⟩

theorem representatives_no_reverse (no:NoInversion a) (i j:EdgeClass a) (g:G)
    (l:a.act g (representative d i).src=(representative d j).dst)
    (r:a.act g (representative d i).dst=(representative d j).src):False:=by
  have eq:a.onEdge g (representative d i)=(representative d j).rev:=Edge.ext l r
  obtain rfl:i=j:=by
    exact (represents d i).symm.trans ((orbitEdge_move (a:=a) g _).symm.trans ((congrArg (orbitEdge a) eq).trans ((orbitEdge_rev (a:=a) _).trans (represents d j))))
  exact no g _ _ (representative d i).edge l r

theorem representatives_same_orbit (i j:EdgeClass a) (g:G)
    (l:a.act g (representative d i).src=(representative d j).src)
    (r:a.act g (representative d i).dst=(representative d j).dst):i=j:=by
  have eq:a.onEdge g (representative d i)=representative d j:=Edge.ext l r
  exact (represents d i).symm.trans ((orbitEdge_move (a:=a) g _).symm.trans ((congrArg (orbitEdge a) eq).trans (represents d j)))

/-- A partial matching in the actual quotient graph of groups gives a
forest, with exact edge fibers on the chosen representatives. Every
component stabilizer acts cocompactly on its tree with precisely the
original stabilizer at each retained vertex. -/
theorem physical_forest [Finite (Orbit a)] (no:NoInversion a) (C:Orbit a→Type) [∀v,Finite (C v)]
    (S:EdgeClass a→Type) (left:∀q,S q→C (sourceOrbit d q)) (right:∀q,S q→C (targetOrbit d q))
    (li:∀q,Injective (left q)) (ri:∀q,Injective (right q)):
    ∃(Ω:Type) (_:Finite Ω) (π:G→*Equiv.Perm Ω) (frame:V→Equiv.Perm Ω) (mark:∀v,C v→Ω)
      (F:Ω→SimpleGraph V),let _:=vertexMulAction a
      let _:=MulAction.compHom Ω π
      (∀v,Injective (mark v)) ∧ (∀(g:G)(v:V)(s:Ω),g•(frame v s)=frame (g•v) s) ∧
      (∀q (i:S q),frame (representative d q).src (mark _ (left q i))=frame (representative d q).dst (mark _ (right q i))) ∧
      (∀q s,(F s).Adj (representative d q).src (representative d q).dst ↔
          s∈Set.range (fun i:S q=>frame (representative d q).src (mark _ (left q i)))) ∧
      ∀c:(sheetGraph F).ConnectedComponent,c.toSimpleGraph.IsTree ∧
        ∃(K:Subgroup G)(inst:MulAction K c),let _:=inst
          Finite (MulAction.orbitRel.Quotient K c) ∧ WNPlane.TreeAction.Preserves K c.toSimpleGraph ∧
          (∀v:c,(MulAction.stabilizer K v).map K.subtype=MulAction.stabilizer G v.val.2) ∧
          ∀v:c,K≤MulAction.stabilizer G v.val.1:=by
  classical
  obtain ⟨Ω,fo,π,frame,mark,inj,move,fixed,glues⟩:=tree_sheet_cover d no C S left right li ri
  let _:=vertexMulAction a
  let _:=MulAction.compHom Ω π
  let _ : Finite (MulAction.orbitRel.Quotient G V):=Finite.of_injective _ (vertexClasses a).injective
  let T:=WellNestedWordProblem.Geometry.TreeSplitting.graph t
  let L (q:EdgeClass a):=(representative d q).src
  let R (q:EdgeClass a):=(representative d q).dst
  let used (q:EdgeClass a):=Set.range (fun i:S q=>frame (L q) (mark _ (left q i)))
  have pres:WNPlane.TreeAction.Preserves G T:=fun g _ _ adj=>a.edge g adj
  have edge (q:EdgeClass a):T.Adj (L q) (R q):=(representative d q).edge
  have fix (v:V) (g:G) (h:g•v=v) (s:Ω):g•s=s:=by
    change π g s=s
    rw [fixed v g h];rfl
  let F:=liftedSubgraph L R used T pres edge
  refine ⟨Ω,fo,π,frame,mark,F,inj,fun g v s=>congrArg (fun σ:Equiv.Perm Ω=>σ s) (move g v),glues,?_,?_⟩
  · exact exact_lift L R used T pres edge (representatives_same_orbit d) (representatives_no_reverse d no) (fun q=>fix (L q))
  · exact selected_component L R used T pres edge (WellNestedWordProblem.Geometry.TreeSplitting.is_tree t) fix

#print axioms physical_forest
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
