import WNBassCommensuratingTree
import WNBassNonemptyPorts
import WNPlaneGeometricFrame
import WNExchangeTorsionFinite
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors WNPlane.ShortCoset MullerSchupp.ParentCosets
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t}

theorem live_of_nontorsion (tf:∀x:G,IsOfFinOrder x→x=1) (live:LiveRims a) : LiveEdges a := by
  intro x y adj
  obtain ⟨g,ne⟩:=live ⟨x,y,adj⟩
  have inf:InfiniteOrder (g:G):=(WNPlane.MapDirections.infinite_iff (g:G)).mpr (fun tor=>ne (Subtype.ext (tf _ tor)))
  exact ⟨g,inf,g.property.1,g.property.2⟩

theorem cyclic_of_abelian_vertices (d:Domain a) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (none:¬∃v,∀g,a.act g v=v) (live:LiveEdges a) (ab:∀q,IsMulCommutative (Fix a (d.point q))) :
    Group.IsVirtuallyCyclic G := by
  obtain ⟨c,inf,all⟩:=global_line none (WNPlane.no_plane m wp) live (representatives_commute d ab)
  let _ : Group.FG G:=WNPlane.fg_of_marking m
  have fg:(commensuratorSubgroup c).FG:=by rw [all]; exact Group.FG.out
  let _ :=WNPlane.Axes.vc_of_fg WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite m wp c inf fg
  apply Group.IsVirtuallyCyclic.of_surjective (commensuratorSubgroup c).subtype
  exact fun g=>⟨⟨g,all ▸ Subgroup.mem_top g⟩,rfl⟩

theorem nonabelian_vertex (d:Domain a) {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (none:¬∃v,∀g,a.act g v=v) (live:LiveEdges a) (nf:¬IsVirtuallyFree G) :
    ∃q,¬IsMulCommutative (Fix a (d.point q)) := by
  by_contra! ab
  let _ :=cyclic_of_abelian_vertices d ⟨m.letters,m.all,m.generates⟩ wp none live ab
  exact nf (WNPlane.virtually_free_of_vc G)

#print axioms cyclic_of_abelian_vertices
#print axioms nonabelian_vertex
end WellNestedWordProblem.BassSerre.CyclicVertex
