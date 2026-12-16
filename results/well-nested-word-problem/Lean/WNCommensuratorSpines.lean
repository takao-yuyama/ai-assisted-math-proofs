import WNPlaneEvaluationDetection
import WNPlaneCoherentAxes
import WNCommensuratorGrowth

/-! A normalized word all of whose evaluations lie in a specified
commensurator varies in just its coherent cyclic subgroup. Finitely many
identity values then provide a finite generating set for the spine values. -/
namespace WNPlane.CommensuratorSpines
open ShortCoset EvaluationProduct
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {F G I T : Type} [Group F] [Group G] [Group.FG F]

theorem relative_value (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (A : Axes.System G)
    (D : Data F G I A.Dir) (aligned : D.axes=A.axis) (d : A.Dir)
    (W : Product F I A.Dir) (f : F→G) (r : G) (real : ∀x,f x=evaluate D.maps D.axes x W*r)
    (hr : r∈commensuratorSubgroup (A.axis d)) (inside : ∀x,f x∈commensuratorSubgroup (A.axis d)) :
    ∀x,f x*r⁻¹∈Subgroup.zpowers (A.axis d) := by
  have eq (x : F) : f x*r⁻¹=evaluate D.maps D.axes x W := by rw [real]; simp
  have member (x) : evaluate D.maps D.axes x W∈commensuratorSubgroup (A.axis d) := by
    rw [←eq]; exact (commensuratorSubgroup _).mul_mem (inside x) ((commensuratorSubgroup _).inv_mem hr)
  obtain trivial|⟨j,rel,q,word⟩ := detects_factor tf m wp D (A.axis d) (A.live d) W member
  · intro x; rw [eq,trivial,map_one]; exact Subgroup.one_mem _
  · rw [aligned] at rel
    obtain rfl := A.unique d j rel
    intro x
    rw [eq,word]
    simp only [evaluate,Monoid.CoprodI.lift_of]
    change D.axes d^(q x).toAdd∈Subgroup.zpowers (A.axis d)
    rw [aligned]
    exact Subgroup.zpow_mem_zpowers _ _

theorem finite_generation (E : Subgroup G) (a z : G) (hz : z∈E) (S : Set G)
    (gen : Subgroup.closure (insert a S)=E) (B : Set G) (fin : B.Finite)
    (cosets : ∀x∈S,∃r∈B,r∈E ∧ x*r⁻¹∈Subgroup.zpowers z) : E.FG := by
  classical
  let B' := fin.toFinset.filter (fun g => g∈E)
  let K := insert a (insert z B')
  have ha : a∈E := gen ▸ Subgroup.subset_closure (Set.mem_insert _ _)
  refine ⟨K,le_antisymm ?_ ?_⟩
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    change g∈K at hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact ha
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact hz
    · exact (Finset.mem_filter.mp hg).2
  · rw [←gen]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have insertZ : z∈Subgroup.closure (K:Set G) := Subgroup.subset_closure (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    rcases hx with rfl|inS
    · exact Subgroup.subset_closure (Finset.mem_insert_self ..)
    obtain ⟨r,hr,re,coset⟩ := cosets x inS
    have rr : r∈Subgroup.closure (K:Set G) := Subgroup.subset_closure
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr hr,re⟩)))
    have diff := (Subgroup.zpowers_le.mpr insertZ) coset
    simpa using (Subgroup.closure (K:Set G)).mul_mem diff rr

#print axioms relative_value
#print axioms finite_generation
end WNPlane.CommensuratorSpines
