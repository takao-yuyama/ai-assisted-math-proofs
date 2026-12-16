import MullerSchuppStructure
import WNPlaneCyclic

/-! An optimal finite cut separating two escaping rays gives a tree
action without a global fixed vertex. An invariant orientation would
force one whole halfspace into a finite union of cosets of the
finite wall stabilizer. -/
namespace WellNestedWordProblem.EndsEssentialTree
open MullerSchupp.NestedWallTree MullerSchupp.CayleyCutWalls MullerSchupp.CenterGeometry MullerSchupp.Layers
open MullerSchupp.OptimalCutGeometry MullerSchupp.OptimalCutSelection MullerSchupp.OptimalCutScore
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G} {k:Nat}

private theorem finite_fiber (m:Marking ev) (C:Chosen ev k) (w v:Wall C) :
    {g:G | pull (invariant C) g w = v}.Finite := by
  classical
  obtain ⟨s,mem⟩ := finite_wall_stabilizer C m w
  by_cases ex:∃y:G,pull (invariant C) y w = v
  · obtain ⟨y,hy⟩ := ex
    apply (s.finite_toSet.image (fun t:G=>t*y)).subset
    intro g hg
    refine ⟨g*y⁻¹,mem _ ?_,by simp⟩
    rw [show pull (invariant C) (g*y⁻¹) w=pull (invariant C) y⁻¹ (pull (invariant C) g w) from pull_mul _ _ _ _,show pull (invariant C) g w=v from hg,← hy]
    exact pull_restore _ y w
  · apply Set.finite_empty.subset
    intro g hg
    exact (ex ⟨g,hg⟩).elim

private theorem finite_disagreement (m:Marking ev) (C:Chosen ev k) (p:Vertex (system C))
    (fixed:∀g:G,move (invariant C) g p = p) (w:Wall C) :
    {g:G | (system C).side w g ≠ p.ori w}.Finite := by
  obtain ⟨s,mem⟩ := p.finite
  apply (s.finite_toSet.biUnion (fun v _=>finite_fiber m C w v)).subset
  intro g hg
  apply Set.mem_iUnion₂.mpr
  refine ⟨pull (invariant C) g w,mem _ ?_,rfl⟩
  have h := congrArg (fun q:Vertex (system C)=>q.ori w) (fixed g)
  change (p.ori (pull _ g w) ^^ (system C).side w g) = p.ori w at h
  change (system C).side w g ≠ p.ori w at hg
  cases q:p.ori (pull _ g w) <;> simp_all

theorem no_fixed (m:Marking ev) (r s:Ray (Edge ev)) {f:G→Bool}
    (finite:MullerSchupp.CutCard.Finite (Boundary (Edge ev) f)) (split:Splits r s f) :
    ∃ k,∀p:Vertex (system (MullerSchupp.Structure.selected m k)),
      ¬∀g:G,move (invariant (MullerSchupp.Structure.selected m k)) g p = p := by
  classical
  let k := weight (Edge ev) f
  obtain ⟨u,op⟩ := exists_optimal r s finite split (le_refl k)
  have normalized : ∃v:G→Bool,v 1=false ∧ Optimal k r s v := by
    cases h:u 1 with
    | false => exact ⟨_,h,op⟩
    | true => exact ⟨neg u,by simp [neg,h],optimal_neg op⟩
  obtain ⟨v,base,best⟩ := normalized
  let C := MullerSchupp.Structure.selected m k
  let w:Wall C := ⟨v,base,r,s,best⟩
  refine ⟨k,?_⟩
  intro p fixed
  obtain ⟨b,hr,hs⟩ := best.1.2.1
  have side := finite_disagreement m C p fixed w
  obtain ⟨t,ht⟩ : ∃t:Ray (Edge ev),Eventually t v (!(p.ori w)) := by
    by_cases h:b=p.ori w
    · exact ⟨s,h ▸ hs⟩
    · exact ⟨r,by rwa [show (!(p.ori w))=b by cases b <;> cases hx:p.ori w <;> simp_all]⟩
  obtain ⟨a,after⟩ := ht
  obtain ⟨z,esc⟩ := t.escapes side.toFinset.toList
  let n := max a z
  apply esc n (Nat.le_max_right ..)
  apply Finset.mem_toList.mpr
  apply side.mem_toFinset.mpr
  change v (t.pt n) ≠ p.ori w
  rw [after _ (Nat.le_max_left ..)]
  cases p.ori w <;> decide

end WellNestedWordProblem.EndsEssentialTree
#print axioms WellNestedWordProblem.EndsEssentialTree.no_fixed
