import WellNestedWordProblem.CubicalGeometry.OrbitPolygonLifts
import WellNestedWordProblem.CubicalGeometry.AllHeightEmbeddedCells
import WellNestedWordProblem.CubicalGeometry.LinkGerms
import WellNestedWordProblem.CubicalGeometry.FillingCubicalLoops

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.LinkProducts Classical
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {seeds:List (Set G)} {ev:T→G}

noncomputable def germCell (a:Germ seeds):Finset (Orientation seeds):={a.base.val,a.tip.val}

theorem germ_point_group (disc:Discrete seeds) (a:Germ seeds) :
    let _:=germAction disc
    MulAction.stabilizer G a=pointGroup (germCell a) := by
  let _:=germAction disc
  dsimp only
  ext g
  rw [MulAction.mem_stabilizer_iff,mem_pointGroup]
  constructor
  · intro same v mem
    rcases (show v=a.base.val ∨ v=a.tip.val by simpa [germCell] using mem) with rfl|rfl
    · exact congrArg (fun s:Germ seeds=>s.base.val) same
    · exact congrArg (fun s:Germ seeds=>s.tip.val) same
  · intro fix
    apply Germ.ext' <;> apply Subtype.ext
    · exact fix _ (by simp [germCell])
    · exact fix _ (by simp [germCell])

theorem germ_model (disc:Discrete seeds) (L:LocalFamily seeds) (a:Germ seeds) :
    let _:=germAction disc
    ∃(i:L.cells) (t:G),MulAction.stabilizer G a=(pointGroup i.val).map (MulAut.conj t).toMonoidHom := by
  let _:=germAction disc
  dsimp only
  have good:Good (germCell a):=⟨edge_cell a.edge,fun p hp=>by
    rcases (show p=a.base.val ∨ p=a.tip.val by simpa [germCell] using hp) with rfl|rfl
    exact a.base.property
    exact a.tip.property⟩
  obtain ⟨t,mem⟩:=L.cover _ good
  let j:L.cells:=⟨_,mem⟩
  have cells:germCell (t•a)=j.val:=by simp [germCell,j]; rfl
  refine ⟨j,t⁻¹,?_⟩
  rw [←cells,←germ_point_group disc (t•a),←MulAction.stabilizer_smul_eq_stabilizer_map_conj,inv_smul_smul]

def OrbitGermPolygons (seeds:List (Set G)) (disc:Discrete seeds) (N:Subgroup G) (n:ℕ):Prop:=
  let _:=germAction disc
  PolygonsLift (germGraph seeds) N n

/-- For arbitrary positive height a single depth suffices to lift all
closed paths up to any prescribed length in the quotient vertex links.
This fixes the kernel orbit of each marked corner, and the starting
germ. No finiteness of positive-dimensional stabilizers is assumed. -/
theorem all_height_link_polygons (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:Discrete seeds) (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (F:Family (fun i:L.cells=>pointGroup i.val)) (n:ℕ):
    ∃d:ℕ,∀{K:∀i:L.cells,Subgroup (pointGroup i.val)} {bad:∀c:F.configs,Finset (setwise G c.val)}
    (f:Filling F K bad),FillingWords.Deep m (fun c=>(f.N c).toSubgroup) d → OrbitGermPolygons seeds disc f.kernel n := by
  let _:=germAction disc
  obtain ⟨R,_,edge⟩:=germ_orbits disc L
  exact polygon_depth m C hyp qc F (germGraph seeds) R edge (germ_model disc L) n

/-- In the same quotient the ordinary word metric is hyperbolic,
paths in the cube graph are filled by squares, every original cell
embeds on its vertex set, and short polygons in vertex links lift. -/
theorem all_height_cubical_quotients (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:Discrete seeds) (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (covers:∀i:L.cells,FiniteTorsionCovers (pointGroup i.val)) (F:Family (fun i:L.cells=>pointGroup i.val)) :
    ∃δ:ℕ,∀(K:∀i:L.cells,Subgroup (pointGroup i.val)) [∀i,(K i).FiniteIndex],
    ∀(bad:∀c:F.configs,Finset (setwise G c.val)),(∀c,1∉bad c) → ∀M n depth:ℕ,
    ∃f:Filling F K bad,HyperbolicMarkedQuotient f.kernel δ ∧ CubicalOrbitLoops seeds disc f.kernel ∧
      CellsEmbedded seeds f.kernel ∧ OrbitGermPolygons seeds disc f.kernel n ∧
      FillingWords.Deep m (fun c=>(f.N c).toSubgroup) depth ∧
      (∀c:F.configs,((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
      Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g≤M} := by
  obtain ⟨δ,fill⟩:=hyperbolic_fillings_from_covers m C hyp _ qc covers F
  obtain ⟨e,embedded⟩:=all_height_embeddings m C hyp L qc F
  refine ⟨δ,?_⟩
  intro K _ bad safe M n depth
  obtain ⟨p,polygons⟩:=all_height_link_polygons m C hyp disc L qc F n
  obtain ⟨f,deep,hyper,per,inj⟩:=fill K bad safe M (max e (max p depth))
  exact ⟨f,hyper,filling_cubical_orbit_loops disc L F K bad f,embedded f (deep.mono (by omega)),
    polygons f (deep.mono (by omega)),deep.mono (by omega),per,inj⟩

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.all_height_cubical_quotients
