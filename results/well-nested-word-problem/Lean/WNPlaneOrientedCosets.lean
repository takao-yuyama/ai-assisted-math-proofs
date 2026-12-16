import WNPlaneFiniteTransporters
import WNEndpointCover

/-! The lines in the finite generic cover are actual left cosets of
axis centralizers. Distinct lines have finite intersections, and a
prescribed oriented transport condition is either empty or a line. -/
namespace WNPlane.OrientedCosets
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open VirtualCentralizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G I X T:Type} [Group G]

def positive (a:G) : Subgroup G := Subgroup.centralizer {a}
def coset (H:Subgroup G) (c:G) : Set G := {x | c⁻¹*x∈H}

theorem positive_le (a:G) : positive a ≤ ShortCoset.commensuratorSubgroup a := by
  intro x hx
  have e := Subgroup.mem_centralizer_singleton_iff.mp hx
  change Related a (x*a*x⁻¹)
  rw [e,mul_inv_cancel_right]; exact MullerSchupp.ParentCosets.related_refl _

theorem rebase (H:Subgroup G) {x c:G} (hx:x∈coset H c) : coset H c=coset H x := by
  ext y
  change c⁻¹*y∈H ↔ x⁻¹*y∈H
  constructor
  · intro hy
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hx) hy
  · intro hy
    simpa [mul_assoc] using H.mul_mem hx hy

def Line (A:Axes.System G) := {s:Set G // ∃d:A.Dir,∃c:G,s=coset (positive (A.axis d)) c}

theorem finite_inter (A:Axes.System G) (lines:MullerSchupp.ParentCosets.LocalLines G) (vc:VCCommensurators G)
    (l k:Line A) (ne:l≠k) : (l.val∩k.val).Finite := by
  classical
  obtain ⟨d,c,el⟩ := l.property
  obtain ⟨e,b,ek⟩ := k.property
  by_cases empty:l.val∩k.val=∅
  · rw [empty]; exact Set.finite_empty
  obtain ⟨x,lx,kx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have left := el.trans (rebase _ (el ▸ lx))
  have right := ek.trans (rebase _ (ek ▸ kx))
  have different : d≠e := by rintro rfl; exact ne (Subtype.ext (left.trans right.symm))
  let H := ShortCoset.commensuratorSubgroup (A.axis d) ⊓ ShortCoset.commensuratorSubgroup (A.axis e)
  have _ : Finite H := VirtualCentralizer.finite_inter lines vc _ _ (A.live _) (A.live _) (fun h => different (A.unique d e h))
  let R : Set G := (fun y:H => x*y.val) '' Set.univ
  apply ((Set.toFinite (Set.univ:Set H)).image (fun y:H => x*y.val)).subset
  intro y hy
  obtain ⟨h,k⟩ := hy
  rw [left] at h
  rw [right] at k
  exact ⟨⟨x⁻¹*y,positive_le _ h,positive_le _ k⟩,Set.mem_univ _,by simp⟩

theorem oriented_test (A:Axes.System G) (d:A.Dir) (target:G) :
    {x:G | Axes.push x (A.axis d)=target}=∅ ∨ ∃l:Line A,{x:G | Axes.push x (A.axis d)=target}=l.val := by
  classical
  let S := {x:G | Axes.push x (A.axis d)=target}
  by_cases emp:S=∅
  · exact Or.inl emp
  obtain ⟨c,hc⟩ := Set.nonempty_iff_ne_empty.mpr emp
  let L : Line A := ⟨coset (positive (A.axis d)) c,d,c,rfl⟩
  refine Or.inr ⟨L,?_⟩
  ext x
  change Axes.push x (A.axis d)=target ↔ c⁻¹*x∈positive (A.axis d)
  rw [←show Axes.push c (A.axis d)=target from hc]
  change x*(A.axis d)*x⁻¹=c*(A.axis d)*c⁻¹ ↔ c⁻¹*x∈Subgroup.centralizer {(A.axis d)}
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro eq
    simpa [mul_assoc] using congrArg (fun t => c⁻¹*t*x) eq
  · intro eq
    calc x*(A.axis d)*x⁻¹=c*((c⁻¹*x)*(A.axis d))*x⁻¹ := by group
         _=c*(A.axis d)*c⁻¹ := by rw [eq]; group

theorem generic_cover [Fintype I] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (vc:VCCommensurators G) (A:Axes.System G)
    (obs:I→X→G) (red:Set X) :
    ∃pieces:List (Set X),(∀Q∈pieces,Q.Nonempty ∧ WellNestedWordProblem.EndpointCover.Generic (fun l:Line A => l.val) obs Q) ∧
      ∀x,x∈red ↔ ∃Q∈pieces,x∈Q :=
  WellNestedWordProblem.EndpointCover.finite_generic_cover _ (finite_inter A
    (TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp)) vc) obs red

#print axioms generic_cover
end WNPlane.OrientedCosets
