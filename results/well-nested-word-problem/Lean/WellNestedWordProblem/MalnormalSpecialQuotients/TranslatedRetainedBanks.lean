import WellNestedWordProblem.MalnormalSpecialQuotients.InducedTreeFibers
import WellNestedWordProblem.MalnormalSpecialQuotients.WallFrameFromOrbitBank
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalCollarCrossings

/-! The subset of native walls retained at a translated collar
is intrinsic to the peripheral coset. Frame coordinates preserve
the distinguished sides of these walls on the actual dual. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open scoped Pointwise
noncomputable section
variable {G W U : Type} [Group G] [MulAction G W]
variable (P : Subgroup G) [MulAction P U]
variable (b : U↪W) (equivariant : ∀ (h : P) u,b (h • u)=h.val • b u)

def translatedRetainedBank (c : G⧸P) : U↪W :=
  b.trans (MulAction.toPerm (inducedRepresentative P c)).toEmbedding

include equivariant in
theorem translated_retained_bank_moves (g : G) (c : G⧸P) (u : U) :
    translatedRetainedBank P b (g • c) (inducedTransport P g c • u)=g • translatedRetainedBank P b c u := by
  change inducedRepresentative P (g • c) • b (inducedTransport P g c • u)=
    g • (inducedRepresentative P c • b u)
  rw [equivariant,←mul_smul,←mul_smul]
  congr 1
  change inducedRepresentative P (g • c)*((inducedRepresentative P (g • c))⁻¹*g*inducedRepresentative P c)=
    g*inducedRepresentative P c
  group

include equivariant in
theorem translated_retained_bank_membership (g : G) (c : G⧸P) (w : W) :
    g • w∈Set.range (translatedRetainedBank P b (g • c)) ↔ w∈Set.range (translatedRetainedBank P b c) := by
  constructor
  · rintro ⟨v,eq⟩
    obtain ⟨u,rfl⟩ := (MulAction.toPerm (inducedTransport P g c)).surjective v
    have result := (translated_retained_bank_moves P b equivariant g c u).symm.trans eq
    exact ⟨u,(MulAction.injective g) result⟩
  · rintro ⟨u,rfl⟩
    exact ⟨inducedTransport P g c • u,translated_retained_bank_moves P b equivariant g c u⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W : Type} [GroupLaw G] [MulAction G W] (list : List W)
variable (side : W→G→Bool)
local notation "A" => (G×WallFrame list)
local instance instGroupLawProdWallFrame_wNMSQTTranslatedRetainedBanks : GroupLaw A := WNPlane.projectLaw A
def framedDistinguishedCut (w : W) : Set A := {g | wallFrameSide list side (w,1) g=true}

local notation "cut" => (framedDistinguishedCut list side)

theorem framed_distinguished_cut_translates
    (natural : ∀ (g : G) w x,side (g • w) (g*x)=side w x) (g : G) (w : W) :
    shifted ((g,1) : A) (cut w)=cut (g • w) := by
  ext x
  let h : A := (g,1)
  have read := framed_wall_side_equivariant side (fun _ : Option (Fin list.length)=>1)
    (Option.map list.get) (fun q : WallFrame list=>q none) natural h (w,1) (h⁻¹*x)
  change wallFrameSide list side (g • w,1) (h*(h⁻¹*x))=wallFrameSide list side (w,1) (h⁻¹*x) at read
  rw [mul_inv_cancel_left] at read
  change (wallFrameSide list side (w,1) (h⁻¹*x)=true) ↔ wallFrameSide list side (g • w,1) x=true
  rw [read]

variable {seeds : List (Set (G×WallFrame list))} (disc : Discrete seeds)
variable (present : ∀ w,framedDistinguishedCut list side w∈orbits seeds)

def framedCutRead (w : W) (x : Vertices seeds) : Bool := by
  classical
  let U : Set A := framedDistinguishedCut list side w
  let S : Set (Set A) := (show Orientation seeds from x.val).chosen
  exact decide (S U)

include present in
theorem framed_cut_reads_distinguished_slice (w : W) (g : G) :
    framedCutRead list side w (groupSite disc ((g,1) : A))=side w g := by
  apply Bool.eq_iff_iff.mpr
  simp only [framedCutRead,decide_eq_true_eq]
  let U : OrientedWalls seeds := ⟨framedDistinguishedCut list side w,present w⟩
  have read := principal_site_reads_cut disc U ((g,1) : A)
  exact read.trans (by
    change wallFrameSide list side (w,1) (g,1)=true ↔ side w g=true
    rw [original_slice_reads_indexed_wall])

theorem framed_cut_read_equivariant
    (natural : ∀ (g : G) w x,side (g • w) (g*x)=side w x) (g : G) (w : W) (x : Vertices seeds) :
    framedCutRead list side (g • w) ((vertexAction disc).smul ((g,1) : A) x)=framedCutRead list side w x := by
  apply Bool.eq_iff_iff.mpr
  simp only [framedCutRead,decide_eq_true_eq]
  change (x.val : Orientation seeds).chosen (shifted (((g,1) : A)⁻¹) (cut (g • w))) ↔
    (x.val : Orientation seeds).chosen (cut w)
  rw [←framed_distinguished_cut_translates list side natural,shift_inv_shift]

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.translated_retained_bank_membership
#print axioms WellNestedWordProblem.Geometry.Walls.framed_cut_read_equivariant
