import WellNestedWordProblem.CubicalGeometry.CliqueUniqueness

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]
variable {F:Family H} {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}

omit [Fintype I] in
/-- Lifting a single variable factor already forces the kernel on
every original cell group into its prescribed finite-index subgroup. -/
theorem ProductsPreserved.cell_kernel {m:Marking ev} {f:Filling F K bad}
    (safe:ProductsPreserved m F f 1) (i:I) : f.kernel.comap (H i).subtype ≤ K i := by
  intro x hx
  change x.val∈f.kernel at hx
  let a:Factor H:=.inr ⟨i,x⟩
  obtain ⟨ys,rel,prod⟩:=safe [a] (by simp [a,factorCost]) (by simpa [a,factorValue] using hx)
  obtain ⟨y,tail,hy,rest,rfl⟩:=List.forall₂_cons_left_iff.mp rel
  cases rest
  obtain ⟨u,rep,coset,_⟩:=hy
  have unit:u=1:=Subtype.ext (rep.trans (by simpa using prod))
  exact (K i).inv_mem_iff.mp (by simpa [unit] using coset)

end WellNestedWordProblem.CubicalGeometry.Depth

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.LinkProducts Classical
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {seeds:List (Set G)} {ev:T→G}

/-- The kernel on the setwise stabilizer of an embedded original cube
already fixes every vertex of the cube. -/
theorem embedded_stabilizer {N:Subgroup G} (embedded:CellsEmbedded seeds N)
    {c:Finset (Orientation seeds)} (good:Good c) : N⊓stabilizer c=N⊓pointGroup c := by
  refine le_antisymm (fun g hg=>⟨hg.1,mem_pointGroup.mpr ?_⟩) (inf_le_inf_left _ (point_le c))
  intro v hv
  have stays:=((show g∈stabilizer c from hg.2) v).mpr hv
  exact (embedded c good v hv _ stays g hg.1 rfl).symm

theorem all_height_cell_quotients (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:Discrete seeds) (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (covers:∀i:L.cells,FiniteTorsionCovers (pointGroup i.val)) (F:Family (fun i:L.cells=>pointGroup i.val)) :
    ∃δ:ℕ,∀(K:∀i:L.cells,Subgroup (pointGroup i.val)) [∀i,(K i).FiniteIndex],
    ∀(bad:∀c:F.configs,Finset (setwise G c.val)),(∀c,1∉bad c) → ∀M n depth:ℕ,
    ∃f:Filling F K bad,HyperbolicMarkedQuotient f.kernel δ ∧ CubicalOrbitLoops seeds disc f.kernel ∧
      CellsEmbedded seeds f.kernel ∧ OrbitGermPolygons seeds disc f.kernel n ∧ OrbitLinkFlag seeds disc f.kernel ∧
      (∀k,(germSystem disc).UniqueClique f.kernel k) ∧
      (∀i:L.cells,f.kernel⊓stabilizer i.val ≤ (K i).map (pointGroup i.val).subtype) ∧
      FillingWords.Deep m (fun c=>(f.N c).toSubgroup) depth ∧
      (∀c:F.configs,((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
      Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g≤M} := by
  obtain ⟨d,uniq⟩:=all_height_unique_depth m C hyp disc L qc F
  obtain ⟨r,products⟩:=product_depth_of_quasiconvex m C hyp qc F 1
  obtain ⟨δ,fill⟩:=all_height_flag_quotients m C hyp disc L qc covers F
  refine ⟨δ,?_⟩
  intro K _ bad safe M n depth
  obtain ⟨f,hq,loops,emb,poly,flag,deep,per,inj⟩:=fill K bad safe M n (max (max d r) depth)
  have left:=deep.mono (Nat.le_max_left ..)
  have local_:=products f (left.mono (Nat.le_max_right ..))
  refine ⟨f,hq,loops,emb,poly,flag,uniq f (left.mono (Nat.le_max_left ..)),?_,
    deep.mono (Nat.le_max_right ..),per,inj⟩
  intro i g hg
  rw [embedded_stabilizer emb (L.good i.val i.property)] at hg
  exact ⟨⟨g,hg.2⟩,local_.cell_kernel i (show g∈f.kernel from hg.1),rfl⟩

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.all_height_cell_quotients
