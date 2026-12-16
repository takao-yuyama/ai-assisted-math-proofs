import WNPlaneMetricPool

/-! A finite pool of actual point and coset tests determines an actual
relative presentation and a uniform electric distance bound, even when
some chosen directions are conjugate. -/
namespace WNPlane.OrientedCosets
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric
open TreeAdjoiningLanguages.MonoidWordMarking (ofSymmetric)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G T J Z:Type} [Group G] {ev:T→G} {A:Relative.Axes G J Z}

theorem electric_left (m:MullerSchupp.CenterGeometry.Marking ev) (P:Presentation A) (c x y:G) :
    (metric m P).d (c*x) (c*y)=(metric m P).d x y := by
  let graph_ := graph m P
  let tr (a:G) : graph_ →g graph_ := {
    toFun := (a*·)
    map_rel' := by
      rintro x y ⟨ne,ord|⟨j,h,mem,eq⟩⟩
      · refine ⟨fun e => ne (mul_left_cancel e),Or.inl ?_⟩
        obtain ⟨t,eq⟩ := ord
        refine ⟨t,?_⟩
        change a*y=a*x*ev t
        change y=x*ev t at eq
        rw [eq,mul_assoc]
      · refine ⟨fun e => ne (mul_left_cancel e),Or.inr ⟨j,h,mem,?_⟩⟩
        change a*y=a*x*h
        change y=x*h at eq
        rw [eq,mul_assoc] }
  have contraction (a x y:G) : graph_.dist (a*x) (a*y)≤graph_.dist x y := by
    obtain ⟨p,eq⟩ := (connected m P).exists_walk_length_eq_dist x y
    have h := graph_.dist_le (p.map (tr a))
    simpa [SimpleGraph.Walk.length_map,eq,tr] using h
  change graph_.dist (c*x) (c*y)=graph_.dist x y
  exact le_antisymm (contraction c x y) (by simpa using contraction c⁻¹ (c*x) (c*y))

theorem electric_pool (tf:TorsionFiniteWP) (m:MullerSchupp.CenterGeometry.Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (axes:WNPlane.Axes.System G)
    (fg:∀a:G,MullerSchupp.ParentCosets.InfiniteOrder a→(ShortCoset.commensuratorSubgroup a).FG)
    (pool:Finset (WellNestedWordProblem.EndpointCover.Test (Line axes) G)) :
    ∃(J Z:Type) (A:Relative.Axes G J Z) (P:Presentation A),
      P.ordinary=m.letters.map ev ∧ Itineraries.SoundReps A P ∧ Powers.BigPowers A.gen ∧
      ∃K:ℕ,∀t∈pool,∀g:G,t.holds Subtype.val g→(metric m P).d 1 g≤K := by
  classical
  obtain ⟨dirs,run⟩ := selected_directions axes pool
  let lab (j:dirs) := axes.axis j.val
  have sym (g:G) (hg:g∈m.letters.map ev) : g⁻¹∈m.letters.map ev := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨u,eq⟩ := m.symmetric t
    exact List.mem_map.mpr ⟨u,m.all _,eq⟩
  obtain ⟨Z,A,P,ord,sound,big,_,per⟩ := WNPlane.Axes.build_family tf (ofSymmetric m) wp lab
    (fun j => axes.live _) (fun j => fg _ (axes.live _)) (m.letters.map ev) sym
  refine ⟨_,Z,A,P,ord,sound,big,run (metric m P) (electric_left m P) ?_⟩
  intro d hd
  let j:dirs := ⟨d,hd⟩
  obtain ⟨c,shift⟩ := per j
  apply conjugate_bound (metric m P) (electric_left m P) c (positive (axes.axis d))
  intro g hg
  have fixed := (shift g).mp (positive_le _ hg)
  apply tagged_edge_length m P
  exact Or.inr ⟨_,_,fixed,(one_mul _).symm⟩

#print axioms electric_left
#print axioms electric_pool
end WNPlane.OrientedCosets
