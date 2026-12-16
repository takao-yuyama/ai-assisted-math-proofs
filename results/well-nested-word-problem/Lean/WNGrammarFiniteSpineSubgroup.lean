import WNGrammarSpineCosets

/-! A finite set of fixed two-cut templates, each ranging over all
genuine blue contexts and all red derivations of its nonterminal, takes
its values inside one finitely generated subgroup of its commensurator. -/
namespace WNPlane.CommensuratorSpines
open WellNestedMCFG WellNestedWordProblem.OrderedBranch WellNestedWordProblem.OrderedBranch.TwoRows WellNestedWordProblem.OrderedBranch.Circular
open MarkedTemplate VirtualCentralizer ShortCoset
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {T N C G U:Type} [Group G]

theorem finite_template_subgroup {Γ:Grammar T N} (wn:Γ.WellNested) (terminal:T→G)
    (unit:∀w∈Γ.language,(w.map terminal).prod=1) {ev:U→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (finite:FiniteAction G) (A:Axes.System G) (d:A.Dir)
    (cases:Set C) (fc:cases.Finite) (atNode:C→N) (u v:C→List (Atom T))
    (order:∀c∈cases,List.IsRotated (((u c)++(v c)).filterMap rawSlot) (List.range (Γ.arity (atNode c))))
    (law:∀c∈cases,∀O,Branch Γ (atNode c) O → ∀r,Γ.Derives (atNode c) r →
      groupValue terminal r (exterior O) (u c)*groupValue terminal r (exterior O) (v c)=1)
    (ins:∀c∈cases,∀O,Branch Γ (atNode c) O → ∀r,Γ.Derives (atNode c) r →
      groupValue terminal r (exterior O) (u c)∈commensuratorSubgroup (A.axis d)) :
    ∃H:Subgroup G,H.FG ∧ H≤commensuratorSubgroup (A.axis d) ∧ A.axis d∈H ∧
      ∀c∈cases,∀O,Branch Γ (atNode c) O → ∀r,Γ.Derives (atNode c) r → groupValue terminal r (exterior O) (u c)∈H := by
  classical
  let E := commensuratorSubgroup (A.axis d)
  obtain ⟨kr,kb,R,B,rf,bf,cover⟩ := grammar_spine_cosets wn terminal unit m wp finite A d
  let ref (p:C×(Fin kr→G)×(Fin kb→G)) := (expr terminal kr kb (u p.1)).eval (Sum.elim p.2.1 p.2.2)
  let S := ref '' (cases ×ˢ (R ×ˢ B))
  have small : S.Finite := (fc.prod (rf.prod bf)).image _
  let generators := insert (A.axis d) (small.toFinset.filter (fun g => g∈E))
  let H := Subgroup.closure (generators:Set G)
  have axis:H.toSubmonoid.carrier (A.axis d) := Subgroup.subset_closure (Finset.mem_insert_self ..)
  refine ⟨H,⟨generators,rfl⟩,(Subgroup.closure_le _).mpr ?_,axis,?_⟩
  · intro g mem
    change g∈generators at mem
    rcases Finset.mem_insert.mp mem with rfl|other
    · exact MullerSchupp.ParentCosets.e_refl _
    · exact (Finset.mem_filter.mp other).2
  · intro c hc O br r dr
    let blue := exterior O
    let rows : Rows T := ⟨fillBlue blue (u c),fillBlue blue (v c)⟩
    have ro : rows.Ordered (Γ.arity (atNode c)) := by
      unfold Rows.Ordered; dsimp [rows]
      simpa only [List.filterMap_append,fill_slots] using (order c hc)
    rw [←fill_value terminal r blue]
    apply spine_reduction wn terminal H dr rows ro
    · intro z dz
      simpa only [rows,fill_value] using law c hc O br z dz
    · intro z sp
      rw [show rows.u=fillBlue blue (u c) from rfl,fill_value]
      obtain ⟨x,hx,y,hy,inside,delta⟩ := cover _ _ (ins c hc) O br z sp
      let origin := ref (c,x,y)
      have base:H.toSubmonoid.carrier origin := by
        apply Subgroup.subset_closure
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨small.mem_toFinset.mpr ⟨(c,x,y),⟨hc,hx,hy⟩,rfl⟩,inside⟩)
      have coset : groupValue terminal z blue (u c)*origin⁻¹∈H := (Subgroup.zpowers_le.mpr axis) delta
      simpa [mul_assoc] using H.mul_mem coset base

#print axioms finite_template_subgroup
end WNPlane.CommensuratorSpines
