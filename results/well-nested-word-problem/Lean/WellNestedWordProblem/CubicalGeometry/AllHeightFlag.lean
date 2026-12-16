import WellNestedWordProblem.CubicalGeometry.FramePolygonDepth
import WellNestedWordProblem.CubicalGeometry.QuotientCliques
import WellNestedWordProblem.CubicalGeometry.AllHeightLinkLoops
import WellNestedWordProblem.CubicalGeometry.LinkFlag

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.LinkProducts WellNestedWordProblem.CubicalGeometry.LinkOrbit Classical
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {seeds:List (Set G)} {ev:T→G}

theorem clique_bound (disc:Discrete seeds) (L:LocalFamily seeds) :
    ∃D:ℕ,∀k (v:Fin k→Germ seeds),(∀i j,i≠j→(germGraph seeds).Adj (v i) (v j))→k≤D := by
  classical
  let _:=germAction disc
  obtain ⟨R,cover⟩:=germ_clique_reps disc L
  refine ⟨R.card,?_⟩
  intro k v adj
  by_cases z:k=0
  · omega
  let S:=Finset.univ.image v
  have mem (i:Fin k):v i∈S:=Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have clique:GermClique S:=by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
    exact adj i j (fun e=>ne (congrArg v e))
  obtain ⟨g,inside⟩:=cover S ⟨_,mem ⟨0,Nat.pos_of_ne_zero z⟩⟩ clique
  let f (i:Fin k):R:=⟨g•v i,inside _ (mem i)⟩
  have injective:Function.Injective f:=by
    intro i j eq
    by_contra ne
    exact (adj i j ne).ne ((MulAction.injective g) (congrArg Subtype.val eq))
  simpa using Fintype.card_le_of_injective f injective

/-- A depth independent of the quotient clique forces every finite
orbit clique to be the full corner of a single original cube. At
each dimension the proof lifts triangles in actual ordered-face
links. In particular, tetrahedra and higher cubes are included. -/
theorem all_height_flag_depth (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:Discrete seeds) (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (F:Family (fun i:L.cells=>pointGroup i.val)):
    ∃d:ℕ,∀{K:∀i:L.cells,Subgroup (pointGroup i.val)} {bad:∀c:F.configs,Finset (setwise G c.val)}
    (f:Filling F K bad),FillingWords.Deep m (fun c=>(f.N c).toSubgroup) d → OrbitLinkFlag seeds disc f.kernel := by
  classical
  let A:=germSystem disc
  obtain ⟨D,bound⟩:=clique_bound disc L
  choose d lifts using fun k:ℕ=>frame_polygon_depth m C hyp disc L qc F k 3
  let depth:=(Finset.range (D+1)).sup d
  refine ⟨depth,?_⟩
  intro K bad f deep
  have law (k:ℕ) (size:k≤D+1):A.LiftClique f.kernel k:=by
    apply A.lift_all
    intro j hj
    exact lifts j f (deep.mono (Finset.le_sup (f:=d) (Finset.mem_range.mpr (by omega))))
  apply flag_from_lifted_germs disc f.kernel
  exact A.all_orbit_cliques f.kernel D bound law

/-- Hyperbolicity, exact peripheral kernels, an embedded vertex set for
each original cube, square fillings of loops, and the full flag property
are simultaneous features of one filling at arbitrary positive height. -/
theorem all_height_flag_quotients (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:Discrete seeds) (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (covers:∀i:L.cells,FiniteTorsionCovers (pointGroup i.val)) (F:Family (fun i:L.cells=>pointGroup i.val)) :
    ∃δ:ℕ,∀(K:∀i:L.cells,Subgroup (pointGroup i.val)) [∀i,(K i).FiniteIndex],
    ∀(bad:∀c:F.configs,Finset (setwise G c.val)),(∀c,1∉bad c) → ∀M n depth:ℕ,
    ∃f:Filling F K bad,HyperbolicMarkedQuotient f.kernel δ ∧ CubicalOrbitLoops seeds disc f.kernel ∧
      CellsEmbedded seeds f.kernel ∧ OrbitGermPolygons seeds disc f.kernel n ∧ OrbitLinkFlag seeds disc f.kernel ∧
      FillingWords.Deep m (fun c=>(f.N c).toSubgroup) depth ∧
      (∀c:F.configs,((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
      Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g≤M} := by
  obtain ⟨d,flag⟩:=all_height_flag_depth m C hyp disc L qc F
  obtain ⟨δ,fill⟩:=all_height_cubical_quotients m C hyp disc L qc covers F
  refine ⟨δ,?_⟩
  intro K _ bad safe M n depth
  obtain ⟨f,hyp',loops,embed,polygons,deep,per,inj⟩:=fill K bad safe M n (max d depth)
  exact ⟨f,hyp',loops,embed,polygons,flag f (deep.mono (Nat.le_max_left ..)),
    deep.mono (Nat.le_max_right ..),per,inj⟩

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.all_height_flag_quotients
