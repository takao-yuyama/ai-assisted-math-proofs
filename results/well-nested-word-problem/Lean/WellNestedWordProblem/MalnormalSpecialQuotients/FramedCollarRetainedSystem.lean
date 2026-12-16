import WellNestedWordProblem.MalnormalSpecialQuotients.FramedPrincipalCollars
import WellNestedWordProblem.MalnormalSpecialQuotients.FramedRetainedPhysicalCuts
import WellNestedWordProblem.CubicalGeometry.TaggedCosets

/-! The retained wall data over all translated collars comes
from the given finite list of edge wall banks. The same data
works in any equivariant Artin chart of the principal dual. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
open WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W I L V : Type} [GroupLaw G] [MulAction G W] [Fintype I] [Fintype L] [Finite V]
variable (frame : List W) (sign : W→G→Bool)
local notation "Γ" => (G×WallFrame frame)
local instance instGroupLawProdWallFrame_wNMSQTFramedCollarRetainedSystem : GroupLaw (G×WallFrame frame) := WNPlane.projectLaw (G×WallFrame frame)
variable {seeds : List (Set (G×WallFrame frame))} (disc : Discrete seeds)
variable {E : L→L→Prop} {X : Local E V} {o : V}
variable (φ : Vertices seeds≃sites X o)
variable [MulAction G (sites X o)]
variable (P : I→Subgroup G) (K : I→Type) [∀ i,MulAction (P i) (K i)]
variable (b : ∀ i,K i↪W)
variable (C : FramedPrincipalCollars (Q:=WallFrame frame) disc P)
local notation "A" => (fun c=>φ '' C.carrier c)
local notation "site" => (groupSite disc)

def retainedCollarBank (c : Coset P) : K c.label↪W :=
  translatedRetainedBank (P c.label) (b c.label) c.coset

def retainedCollarWallMove (g : G) (c : Coset P) : K c.label≃K (g • c).label :=
  MulAction.toPerm (inducedTransport (P c.label) g c.coset)

def retainedCollarRead (c : Coset P) : K c.label→sites X o→Bool :=
  retainedFramedRead frame sign φ (retainedCollarBank P K b c)

variable (mapNat : ∀ i (h : P i) k,b i (h • k)=h.val • b i k)
variable (natural : ∀ (g : G) w x,sign (g • w) (g*x)=sign w x)

include mapNat natural in
omit [Fintype I] [Fintype L] [Finite V] in
theorem retained_collar_read_equivariant
    (chartNat : ∀ (g : G) (x : Vertices seeds),
      φ ((framedPrincipalSliceAction (Q:=WallFrame frame) disc).smul g x)=g • φ x) (g : G) (c : Coset P) (k : K c.label) (x : sites X o) :
    retainedCollarRead frame sign φ P K b (g • c) (retainedCollarWallMove P K g c k) (g • x)=
      retainedCollarRead frame sign φ P K b c k x := by
  have read : retainedCollarBank P K b (g • c) (retainedCollarWallMove P K g c k)=
      g • retainedCollarBank P K b c k :=
    translated_retained_bank_moves (P c.label) (b c.label)
      (mapNat c.label) g c.coset k
  have chart : φ.symm (g • x)=(vertexAction disc).smul ((g,1) : Γ) (φ.symm x) := by
    exact φ.injective ((φ.apply_symm_apply _).trans
      (((chartNat g (φ.symm x)).trans (congrArg (fun u=>g • u) (φ.apply_symm_apply x))).symm))
  change framedCutRead frame sign
    (retainedCollarBank P K b (g • c) (retainedCollarWallMove P K g c k)) (φ.symm (g • x)) =
      framedCutRead frame sign (retainedCollarBank P K b c k) (φ.symm x)
  exact (congrArg₂ (framedCutRead frame sign) read chart).trans
    (framed_cut_read_equivariant frame sign disc natural g (retainedCollarBank P K b c k) (φ.symm x))

omit [Fintype I] [MulAction G W] [Fintype L] [Finite V] [MulAction G (sites X o)] in
theorem original_group_sites_in_moved_base_carrier (c : Coset P) (x : G) (inP : x∈P c.label) :
    let g := inducedRepresentative (P c.label) c.coset
    φ (site ((g*x,1) : Γ))∈A c := by
  let g := inducedRepresentative (P c.label) c.coset
  have eq : (QuotientGroup.mk (g*x) : G⧸P c.label)=c.coset := by
    rw [←induced_representative_class (P c.label) c.coset]
    exact QuotientGroup.eq.mpr (by
      rw [show (g*x)⁻¹*g=x⁻¹ by group]
      exact (P c.label).inv_mem inP)
  have correct : representative P c.label (g*x)=c := by
    cases c
    exact congrArg (Coset.mk _) eq
  exact ⟨site ((g*x,1) : Γ),correct ▸ C.contains c.label (g*x),rfl⟩

include natural in
omit [MulAction G (sites X o)] in
theorem framed_collar_system_has_physical_retained_banks
    (ir : ∀ a,¬E a a)
    (iso : ∀ x y,(metric X o).d (φ x) (φ y)=(regionDistance (principal seeds 1)).d x y)
    (present : ∀ w,framedDistinguishedCut frame sign w∈orbits seeds)
    (distinct : ∀ {w z : W},w≠z →
      framedDistinguishedCut frame sign w≠framedDistinguishedCut frame sign z ∧
      framedDistinguishedCut frame sign w≠(framedDistinguishedCut frame sign z)ᶜ)
    (visible : ∀ i k,∃ x∈P i,∃ y∈P i,sign (b i k) x≠sign (b i k) y) :
    ∃ p : ∀ c : Coset P,K c.label↪PhysicalWall E,
      (∀ c k (x y : sites X o),retainedCollarRead frame sign φ P K b c k x≠
        retainedCollarRead frame sign φ P K b c k y ↔
        developedArtinSign (p c k) x≠developedArtinSign (p c k) y) ∧
      ∀ c k,∃ x∈A c,∃ y∈A c,retainedCollarRead frame sign φ P K b c k x≠
        retainedCollarRead frame sign φ P K b c k y := by
  have onOne (c : Coset P) :=
    framed_bank_realizes_retained_physical_cuts frame sign disc φ (retainedCollarBank P K b c)
      ir iso present distinct (A c) (by
        intro k
        obtain ⟨x,hx,y,hy,opposite⟩ := visible c.label k
        let g := inducedRepresentative (P c.label) c.coset
        refine ⟨g*x,g*y,original_group_sites_in_moved_base_carrier frame disc φ P C c x hx,
          original_group_sites_in_moved_base_carrier frame disc φ P C c y hy,?_⟩
        change sign (g • b c.label k) (g*x)≠sign (g • b c.label k) (g*y)
        rwa [natural,natural])
  choose p read seen using onOne
  exact ⟨p,read,seen⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.framed_collar_system_has_physical_retained_banks

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.retained_collar_read_equivariant

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.retainedCollarRead
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.retainedCollarWallMove
