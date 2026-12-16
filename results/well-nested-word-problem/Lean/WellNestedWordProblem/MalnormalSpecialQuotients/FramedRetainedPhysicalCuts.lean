import WellNestedWordProblem.MalnormalSpecialQuotients.TranslatedRetainedBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.ContactChartMetric

/-! The framed realization of any selected incident bank gives
the retained physical walls of a collar. Their side reads agree
on the whole development and specialize to the original bank
on the distinguished group slice. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W K L V : Type} [GroupLaw G] [MulAction G W] [Fintype L] [Finite V]
variable (list : List W) (side : W→G→Bool)
local notation "Γ" => (G×WallFrame list)
local instance instGroupLawProdWallFrame_wNMSQTFramedRetainedPhysicalCuts : GroupLaw Γ := WNPlane.projectLaw Γ
variable {seeds : List (Set (G×WallFrame list))} (disc : Discrete seeds)
variable {E : L→L→Prop} {X : Local E V} {o : V}
variable (φ : Vertices seeds≃sites X o)
variable (b : K↪W)

def retainedFramedRead (k : K) (x : sites X o) : Bool :=
  framedCutRead list side (b k) (φ.symm x)

theorem retained_framed_read_on_port (present : ∀ w,framedDistinguishedCut list side w∈orbits seeds)
    (k : K) (g : G) :
    retainedFramedRead list side φ b k (φ (groupSite disc ((g,1) : Γ)))=side (b k) g := by
  unfold retainedFramedRead
  rw [φ.symm_apply_apply,framed_cut_reads_distinguished_slice list side disc present]

theorem framed_bank_realizes_retained_physical_cuts
    (ir : ∀ a,¬E a a)
    (iso : ∀ x y,(metric X o).d (φ x) (φ y)=(regionDistance (principal seeds 1)).d x y)
    (present : ∀ w,framedDistinguishedCut list side w∈orbits seeds)
    (distinct : ∀ {w z : W},w≠z →
      framedDistinguishedCut list side w≠framedDistinguishedCut list side z ∧
      framedDistinguishedCut list side w≠(framedDistinguishedCut list side z)ᶜ)
    (C : Set (sites X o))
    (visible : ∀ k,∃ g h : G,φ (groupSite disc ((g,1) : Γ))∈C ∧
      φ (groupSite disc ((h,1) : Γ))∈C ∧ side (b k) g≠side (b k) h) :
    ∃ p : K↪PhysicalWall E,
      (∀ k (x y : sites X o),
        retainedFramedRead list side φ b k x≠retainedFramedRead list side φ b k y ↔
          developedArtinSign (p k) x≠developedArtinSign (p k) y) ∧
      ∀ k,∃ x∈C,∃ y∈C,retainedFramedRead list side φ b k x≠retainedFramedRead list side φ b k y := by
  let U (k : K) : OrientedWalls seeds := ⟨framedDistinguishedCut list side (b k),present _⟩
  have split (k : K) : (U k).val.Nonempty ∧ (U k).valᶜ.Nonempty := by
    obtain ⟨g,h,_,_,diff⟩ := visible k
    have left : ((g,1) : Γ)∈(U k).val ↔ side (b k) g=true := by
      change wallFrameSide list side (b k,1) (g,1)=true ↔ side (b k) g=true
      rw [original_slice_reads_indexed_wall]
    have right : ((h,1) : Γ)∈(U k).val ↔ side (b k) h=true := by
      change wallFrameSide list side (b k,1) (h,1)=true ↔ side (b k) h=true
      rw [original_slice_reads_indexed_wall]
    by_cases atG : side (b k) g=true
    · refine ⟨⟨(g,1),left.mpr atG⟩,(h,1),?_⟩
      exact fun mem=>diff (atG.trans (right.mp mem).symm)
    · refine ⟨⟨(h,1),right.mpr ?_⟩,(g,1),fun hg=>atG (left.mp hg)⟩
      have bit : ∀ a b : Bool,a≠true → a≠b → b=true := by decide
      exact bit _ _ atG diff
  obtain ⟨p,physical⟩ := marked_halfspaces_embed_as_physical_walls disc φ ir iso U split
    (fun ne=>distinct (fun same=>ne (b.injective same)))
  refine ⟨p,?_ ,?_⟩
  · intro k x y
    obtain ⟨u,rfl⟩ := φ.surjective x
    obtain ⟨v,rfl⟩ := φ.surjective y
    have bool (z : Vertices seeds) : retainedFramedRead list side φ b k (φ z)=true ↔
        (U k).val∈z.val.chosen := by
      simp only [retainedFramedRead,φ.symm_apply_apply,framedCutRead,decide_eq_true_eq]
      rfl
    rw [ne_eq,Bool.eq_iff_iff,bool,bool]
    exact physical k u v
  · intro k
    obtain ⟨g,h,hg,hh,diff⟩ := visible k
    refine ⟨φ (groupSite disc ((g,1) : Γ)),hg,φ (groupSite disc ((h,1) : Γ)),hh,?_⟩
    rw [retained_framed_read_on_port list side disc φ b present,
      retained_framed_read_on_port list side disc φ b present]
    exact diff

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.framed_bank_realizes_retained_physical_cuts
