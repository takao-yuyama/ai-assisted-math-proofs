import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralProjection

/-! Over each vertex of the folded graph, retain the physical darts
in all its lifts. The marked turns are those of the folded vertex,
but their endpoints still distinguish the lifts. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}
variable (P : Projection H G)

abbrev Fiberedart (v : G.V) :=
  {a : Lit H.E' // P.vertexMap (initialEnd H.src H.dst a) = v ∧
    ∃ s : H.Visit, (H.dart s).1 = a.1}

theorem dart_label (d : Lit H.E') : G.dartLabel (P.dartMap d) = H.dartLabel d :=
  Prod.ext (P.label d.1) rfl

def fiberInclude {u : H.V} {v : G.V} (at_v : P.vertexMap u = v) (a : H.Darts u) :
    P.Fiberedart v := by
  refine ⟨a.val,(congrArg P.vertexMap (H.dart_origin u a)).trans at_v,?_⟩
  obtain ⟨f,_,read⟩ := a.property
  exact (congrArg Prod.fst read) ▸ H.flag_edge f

theorem fiberInclude_injective {u : H.V} {v : G.V} (at_v : P.vertexMap u = v) :
    Function.Injective (P.fiberInclude at_v) :=
  fun _ _ eq => Subtype.ext (congrArg (fun d : P.Fiberedart v => d.val) eq)

def fiberAt {v : G.V} (a : P.Fiberedart v) {u : H.V} (at_u : initialEnd H.src H.dst a.val = u) :
    H.Darts u := by
  refine ⟨a.val,?_⟩
  let d := H.oriented ⟨a.val.1,a.property.2⟩ a.val.2
  obtain ⟨f,site,hit⟩ := d.property
  exact ⟨f,site.trans at_u,hit⟩

theorem fiberInclude_at {v : G.V} (a : P.Fiberedart v) {u : H.V}
    (at_u : initialEnd H.src H.dst a.val = u) (at_v : P.vertexMap u = v) :
    P.fiberInclude at_v (P.fiberAt a at_u) = a := rfl

section

variable [Fintype I]

noncomputable def liftFlag (v : G.V) (f : Active (G.used v)) : Flag H.Visit :=
  (P.visitMap.symm (G.visitOf v f.val.1 f.property),f.val.2)

theorem liftFlag_site (v : G.V) (f : Active (G.used v)) :
    P.vertexMap (H.vertex (P.liftFlag v f).1) = v := by
  rw [P.vertex]
  change G.vertex (P.visitMap (P.visitMap.symm (G.visitOf v f.val.1 f.property))) = v
  rw [Equiv.apply_symm_apply, G.visit_site]

theorem liftFlag_phase (v : G.V) (f : Active (G.used v)) :
    (H.phase (P.liftFlag v f).1,(P.liftFlag v f).2) = f.val := by
  apply Prod.ext
  · rw [← P.phase (P.liftFlag v f).1]
    change G.phase (P.visitMap (P.visitMap.symm (G.visitOf v f.val.1 f.property))) = f.val.1
    rw [Equiv.apply_symm_apply, G.visit_phase]
  · rfl

theorem liftFlag_eq {v : G.V} (p : Active (G.used v)) (f : Flag H.Visit)
    (site : P.vertexMap (H.vertex f.1) = v) (mark : (H.phase f.1,f.2) = p.val) :
    P.liftFlag v p = f := by
  apply Prod.ext
  · apply P.visitMap.injective
    change P.visitMap (P.visitMap.symm (G.visitOf v p.val.1 p.property)) = P.visitMap f.1
    rw [Equiv.apply_symm_apply]
    exact G.visit_eq v p.val.1 p.property (P.visitMap f.1) ((P.vertex f.1).symm.trans site)
      ((P.phase f.1).trans (congrArg Prod.fst mark))
  · exact (congrArg (fun a : WellNestedWordProblem.GraphPair.Flag (Tag w) => a.2) mark).symm

theorem projected_used {v : G.V} {u : H.V} (at_v : P.vertexMap u = v) {t : Tag w}
    (used : t ∈ H.used u) : t ∈ G.used v := by
  obtain ⟨s,site,phase⟩ := H.mem_used.mp used
  exact G.mem_used.mpr ⟨P.visitMap s,(P.vertex s).symm.trans ((congrArg P.vertexMap site).trans at_v),
    (P.phase s).trans phase⟩

noncomputable def fiberOwner (v : G.V) (f : Active (G.used v)) : P.Fiberedart v :=
  ⟨H.flagDart (P.liftFlag v f),
    (congrArg P.vertexMap (H.flag_origin _)).trans (P.liftFlag_site v f), H.flag_edge _⟩

theorem fiberOwner_full (v : G.V) : Function.Surjective (P.fiberOwner v) := by
  intro d
  obtain ⟨f,site,read⟩ := (P.fiberAt d rfl).property
  have at_v := (congrArg P.vertexMap site).trans d.property.1
  have used : H.phase f.1 ∈ G.used v :=
    G.mem_used.mpr ⟨P.visitMap f.1,(P.vertex f.1).symm.trans at_v,P.phase f.1⟩
  let flag : Active (G.used v) := ⟨(H.phase f.1,f.2),used⟩
  refine ⟨flag,Subtype.ext ?_⟩
  change H.flagDart (P.liftFlag v flag) = d.val
  rw [P.liftFlag_eq flag f at_v rfl]
  exact read

/-- The union of the upstairs local pieces over a single middle
vertex, with its turn set read in the prescribed target alphabet. -/
noncomputable def fiberPiece (v : G.V) : LocalPiece (turnGerm (cyclicNext w) (cyclicDir w)) where
  used := G.used v
  V := P.Fiberedart v
  owner := P.fiberOwner v
  full := P.fiberOwner_full v
  imageGerm d := H.dartLabel d.val
  maps_to f := by
    change H.dartLabel (H.flagDart (P.liftFlag v f)) = turnGerm (cyclicNext w) (cyclicDir w) f.val
    rw [H.flag_label, P.liftFlag_phase]

theorem fiber_owner_include {u : H.V} {v : G.V} (at_v : P.vertexMap u = v)
    (p : Active (H.used u)) :
    (P.fiberPiece v).owner ⟨p.val,P.projected_used at_v p.property⟩ =
      P.fiberInclude at_v ((H.localPiece u).owner p) := by
  let f : Flag H.Visit := (H.visitOf u p.val.1 p.property,p.val.2)
  let q : Active (G.used v) := ⟨p.val,P.projected_used at_v p.property⟩
  have site : P.vertexMap (H.vertex f.1) = v :=
    (congrArg P.vertexMap (H.visit_site u p.val.1 p.property)).trans at_v
  have phase : (H.phase f.1,f.2) = q.val := Prod.ext (H.visit_phase u p.val.1 p.property) rfl
  exact Subtype.ext (congrArg H.flagDart (P.liftFlag_eq q f site phase))

end
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.fiberPiece
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.fiber_owner_include
