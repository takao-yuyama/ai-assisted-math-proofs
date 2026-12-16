import WellNestedWordProblem.RelativeSurfaceMaps.DevelopedCosets
import WNSurfaceGraphArbitrarySite
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.PathImmersion WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E H U:Type} {X:I→Type} [Group H] {t:Rooted U}
variable (D:Datum X E) (ls:List E) (all:∀e,e∈ls) (d:Full D H) (a:Action H U t) (loc:I⊕E→U)

structure OpenDevelopment where
  vertex:∀i (x:FreeGroup (X i)),a.act (FreeGroup.lift (d.vertex i) x) (loc (.inl i))=loc (.inl i)
  middle:∀e,a.act (value (d.vertex (D.src e)) (D.front e)) (loc (.inr e))=loc (.inr e)
  edge:∀{u w} (k:Half D u w),t.Adj (loc u) (a.act (rawJump D d k) (loc w))
  distinct:∀e,loc (.inl (D.src e))≠a.act (d.seam e) (loc (.inl (D.dst e)))
  stars:∀i (q s:Socket D (.inl i)) (x:FreeGroup (X i)),
    a.act (FreeGroup.lift (d.vertex i) x) (rawNeighbor D d a loc q)=rawNeighbor D d a loc s→
      q=s ∧ x∈Subgroup.zpowers (localRim D s.snd)

variable {D d a loc}
noncomputable def OpenDevelopment.chart (S:OpenDevelopment D d a loc):
    Target (graph D ls all) a (basedHom D ls all d):=by
  let φ:=basedHom D ls all d
  let p:=siteAt D d a loc
  have fixV (i:I) (k:(diagram D ls all).localGroup i):a.act (φ (k:Core D ls)) (p (.inl i))=p (.inl i):=
    raw_fixed D ls all d a loc i (S.vertex i) k
  apply target D ls all a φ p
  · rintro (i|e) k
    · exact fixV i k
    · obtain ⟨k,n,hn⟩:=k
      change a.act (φ k) (p (.inr e))=p (.inr e)
      rw [←hn,map_zpow]
      have f:φ (first D ls all e)∈fixer a (p (.inr e)):=by
        change a.act (φ (first D ls all e)) (p (.inr e))=p (.inr e)
        simpa only [φ,framed_first,p,siteAt,frame,Sum.elim_inr,Sum.elim_inl,←act_mul,mul_assoc,
          inv_mul_cancel_left,inv_mul_cancel,mul_one] using congrArg (a.act (gauge D.tree d.seam (D.src e))) (S.middle e)
      exact (fixer a _).zpow_mem f n
  · exact fun k=>raw_adj D ls all d a loc k (S.edge k)
  · rintro (i|e)
    · exact raw_stars D ls all d a loc i (S.stars i)
    · apply mid_stars D ls all a φ p fixV e
      intro same
      have right:a.act (φ (seam D ls all e)) (p (.inl (D.dst e)))=
          a.act (frame D d (.inr e)) (a.act (d.seam e) (loc (.inl (D.dst e)))):=
        framed_neighbor D ls all d a loc ⟨_,Half.leave e⟩
      rw [right] at same
      exact S.distinct e (cancel_act a _ same)

theorem vertex_recovery (M:Target (graph D ls all) a φ) (i j:I) (x:Core D ls)
    (same:a.act (φ x) (M.site (.inl j))=M.site (.inl i)):
    i=j ∧ x∈(diagram D ls all).localGroup i:=by
  obtain ⟨q,hq⟩:=between (reversed D ls all) D.tree.tree.root (reaches D ls all) (generates D ls all) i j x
  obtain ⟨w,hw⟩:=expand D ls all q
  have eq:=hw.trans hq
  obtain ⟨id,belongs⟩:=M.vertex_coset w (eq ▸ same)
  exact ⟨Sum.inl.inj id,eq ▸ belongs⟩

theorem OpenDevelopment.faithful (S:OpenDevelopment D d a loc)
    (faithful:Function.Injective (FreeGroup.lift (d.vertex D.tree.tree.root))):
    Function.Injective (basedHom D ls all d):=by
  apply (injective_iff_map_eq_one _).mpr
  intro x gone
  let i:=D.tree.tree.root
  obtain ⟨_,⟨b,hb⟩⟩:=vertex_recovery ls all (S.chart ls all) i i x (by rw [gone,act_one])
  change FreeGroup.lift ((names D ls all).vertex i) b=x at hb
  rw [←hb,framed_vertex] at gone
  have one:b=1:=faithful (by simpa [frame,i] using gone)
  rw [←hb,one,map_one]

#print axioms vertex_recovery
#print axioms OpenDevelopment.faithful
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
