import WNSurfaceGraphIntermediateEssential
import WNSurfaceGraphRemarking
namespace WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E U G:Type} [Fintype I] [Fintype E] [Group G] {w:Multiword I E} {t:Rooted U}
variable (M:Realization w) (positive:∀j,0<(w j).length) (p:BasePieces M)
variable (f:FreeGroup E→*G) (a:Action G U t) (sites:I→U)

noncomputable def baseMap := f.comp ((system w).middleEmbedding M.gluing p)
noncomputable def liftedSite (q:InPiece M positive p) :=
  a.act (f (toPeripheral M positive q)) (sites q.val.1)

/-- A geometric marking of a relative free factor of Δ inherits
the ambient peripheral-coset test. A marking can rotate and reverse
any selected peripheral independently. -/
theorem factor_stars {A J:Type} [Group A] (ι:A→*FreeGroup (BaseBasis M p)) (injective:Function.Injective ι)
    (use_:J→InPiece M positive p) (distinct:Function.Injective use_)
    (rim:J→A) (r:J→FreeGroup (BaseBasis M p)) (b:J→Bool)
    (reads:∀j,ι (rim j)=r j*signed (b j) (basedRim M positive (use_ j))*(r j)⁻¹)
    (ground:∀i j x,a.act (f x) (sites i)=sites j → i=j ∧ x∈Subgroup.zpowers (value FreeGroup.of (w j)))
    (i j:J) (x:A)
    (hit:a.act (baseMap M p f (ι x))
        (a.act (baseMap M p f (r i)) (liftedSite M positive p f a sites (use_ i)))=
      a.act (baseMap M p f (r j)) (liftedSite M positive p f a sites (use_ j))) :
    i=j ∧ x∈Subgroup.zpowers (rim j) :=
  remark_stars ι (baseMap M p f) a (liftedSite M positive p f a sites) (basedRim M positive) use_ r rim b injective distinct reads
    (fun q v k=>middle_essential M positive p f a sites ground q v k) i j x hit

#print axioms factor_stars
end WellNestedWordProblem.GraphPair.Whitehead.Maximum
