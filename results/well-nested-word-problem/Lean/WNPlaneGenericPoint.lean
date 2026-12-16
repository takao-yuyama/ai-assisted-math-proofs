import WNPlaneGenericLabels

/-! Choose one red point for a finite list of syllable occurrences.
Every coincidence of transported, oriented factor labels there holds
on the entire red piece and comes with one point or coset containing
all the relevant relative partial products. -/
namespace WNPlane.EvaluationProduct
open VirtualCentralizer OrientedCosets WellNestedWordProblem.EndpointCover
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I T R X:Type} [Group F] [Group G]

private theorem pick {J L Y:Type} (lines:L→Set Y) (obs:J→X→Y) (Q:Set X) (generic:Generic lines obs Q)
    (tests:List (J×Test L Y)) : ∃x∈Q,∀p∈tests,p.2.holds lines (obs p.1 x)→∀y∈Q,p.2.holds lines (obs p.1 y) := by
  classical
  let bad := tests.filter (fun p => decide (∃x∈Q,¬p.2.holds lines (obs p.1 x)))
  have non (p:J×Test L Y) (hp:p∈bad) : ∃x∈Q,¬p.2.holds lines (obs p.1 x) :=
    of_decide_eq_true (List.mem_filter.mp hp).2
  obtain ⟨x,hx,all⟩ := generic bad non
  refine ⟨x,hx,?_⟩
  intro p hp hit y hy
  by_contra no
  exact all p (List.mem_filter.mpr ⟨hp,decide_eq_true ⟨y,hy,no⟩⟩) hit

theorem generic_point [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (vc:VCCommensurators G) (A:Axes.System G) (f:I→F→*G)
    (rows:R→X→G) (Q:Set X) (gen:Generic (fun l:Line A => l.val) (fun p:R×R => fun x => (rows p.1 x)⁻¹*rows p.2 x) Q)
    (occ:List (R×Raw A f)) :
    ∃x∈Q,∀u∈occ,∀v∈occ,
      carry (rows u.1 x) (rawValue A f u.2)=carry (rows v.1 x) (rawValue A f v.2) →
      (∀y∈Q,carry (rows u.1 y) (rawValue A f u.2)=carry (rows v.1 y) (rawValue A f v.2)) ∧
      ∃p:Test (Line A) G,∀y∈Q,p.holds Subtype.val ((rows u.1 y)⁻¹*rows v.1 y) := by
  classical
  choose ts characterize using tests_for tf m wp vc A f
  let tests := occ.flatMap (fun u => occ.flatMap (fun v => (ts u.2 v.2).map (fun p => ((u.1,v.1),p))))
  obtain ⟨x,hx,all⟩ := pick _ _ Q gen tests
  refine ⟨x,hx,?_⟩
  intro u hu v hv equal
  obtain ⟨p,hp,hit⟩ := (characterize _ _ _).mp ((carry_eq ..).mp equal)
  have mem : ((u.1,v.1),p)∈tests :=
    List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨p,hp,rfl⟩⟩⟩
  have stable := all _ mem hit
  exact ⟨fun y hy => (carry_eq ..).mpr ((characterize _ _ _).mpr ⟨p,hp,stable y hy⟩),p,stable⟩

end WNPlane.EvaluationProduct
