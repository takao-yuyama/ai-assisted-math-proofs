import WellNestedWordProblem.MalnormalSpecialQuotients.VertexWallBankAssembly
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFrameVirtualModel
import WellNestedWordProblem.MalnormalSpecialQuotients.ContactChartMetric
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalCutCorrespondence
import WellNestedWordProblem.CubicalGeometry.HeightOneCells

/-! A proper vertex bank with finite frames has an actual special
Artin chart. The indexed incoming wall cuts occur in that chart
and retain their specified readings on the group slice. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T I : Type} [GroupLaw G] [Fintype I] {ev : T→G} {m : Marking ev}
variable (B : MarkedCutBank m I)

set_option maxHeartbeats 1300000 in
theorem framed_vertex_development_of_proper_bank
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C) (model : VirtualFiniteSpecialModel G)
    (proper : ∀ r,{h : G | (physicalSeparators B.wallSide 1 h).ncard≤r}.Finite) :
    letI := WNPlane.projectLaw (G×WallFrame B.representatives)
    let Γ := G×WallFrame B.representatives
    letI : Group Γ := Electric.Combing.toGroup Γ
    letI : Monoid Γ := (Electric.Combing.toGroup Γ).toMonoid
    let trace (w : B.Walls) : Set Γ := {g | wallFrameSide B.representatives B.wallSide (w,1) g=true}
    ∃ (seeds : List (Set Γ)) (disc : Discrete seeds) (N : FiniteIndexNormalSubgroup Γ),
      Nonempty (LocalFamily seeds) ∧
      (letI := vertexAction disc; ∀ x : Vertices seeds,Finite (MulAction.stabilizer Γ x)) ∧
      Nonempty (ContactArtinChart (seeds:=seeds) N.toSubgroup disc) ∧
      (∀ w : B.Walls,trace w∈orbits seeds) ∧
      ∀ {u v : B.Walls},u≠v → trace u≠trace v ∧ trace u≠(trace v)ᶜ := by
  classical
  let Q := WallFrame B.representatives
  let Γ := G×Q
  let law : GroupLaw Γ := WNPlane.projectLaw Γ
  let _ := law
  let n := finiteFrameMarking (Q:=Q) m
  have hyper := finite_frame_hyperbolicity (Q:=Q) m C hyp
  have liftModel : @VirtualFiniteSpecialModel Γ (@Electric.Combing.toGroup Γ law) := by
    have e : @Electric.Combing.toGroup Γ law=Prod.instGroup := Group.ext rfl
    exact Eq.mp (congrArg (fun gr=>@VirtualFiniteSpecialModel Γ gr) e.symm)
      (virtual_model_of_product_with_finite_frame (Q:=Q) model)
  let _ : Group Γ := @Electric.Combing.toGroup Γ law
  let _ : Monoid Γ := (@Electric.Combing.toGroup Γ law).toMonoid
  obtain ⟨seeds,disc,⟨family⟩,cells,wallFound,wallDistinct⟩ := B.indexed_principal_dual C hyp proper
  let _ := vertexAction disc
  have stabs (x : Vertices seeds) : Finite (MulAction.stabilizer Γ x) := by
    let cell : Finset (Orientation seeds) := {x.val}
    let _ : Finite (stabilizer cell) := cells cell (singleton_good x.property)
    let embed (g : MulAction.stabilizer Γ x) : stabilizer cell := ⟨g.val,by
      have h : g.val • x=x := g.property
      have done : translateChoice g.val x.val=x.val := congrArg Subtype.val h
      intro y
      change translateChoice g.val y∈cell ↔ y∈cell
      simp only [cell,Finset.mem_singleton]
      constructor
      · intro read
        have eq := congrArg (translateChoice g.val⁻¹) (read.trans done.symm)
        simpa only [translateChoice_mul,inv_mul_cancel,translateChoice_one] using eq
      · rintro rfl
        exact done⟩
    exact Finite.of_injective embed (fun _ _ h=>Subtype.ext (congrArg (fun g : stabilizer cell=>g.val) h))

  obtain ⟨N,contacts⟩ := special_cover_on_dual_action n (C+2) hyper liftModel disc family stabs
    (principal_wall_stabilizers_quasiconvex disc n (C+2) hyper family stabs)
  exact ⟨seeds,disc,N,⟨family⟩,stabs,contact_cover_has_actual_artin_chart N.toSubgroup disc family contacts,
    wallFound,wallDistinct⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.framed_vertex_development_of_proper_bank
