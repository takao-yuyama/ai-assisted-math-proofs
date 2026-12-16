import WellNestedWordProblem.MalnormalSpecialQuotients.FramedCollarRetainedSystem
import WellNestedWordProblem.MalnormalSpecialQuotients.ChartCollarMetricTransfer
import WellNestedWordProblem.MalnormalSpecialQuotients.FramedChartCollarGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformTranslatedCollarSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformCarrierWallSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.ExactHorizontalCollarSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.RetainedArtinFamilyActions

/-! Carriers in the framed dual retain the proper individual
edge-wall separations after passing to their Artin charts. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W I L V : Type} [GroupLaw G] [MulAction G W] [Fintype I] [Fintype L] [Finite V]
variable (frame : List W) (sign : W → G → Bool)
local notation "Γ" => (G × WallFrame frame)
local instance instGroupLawProdWallFrame_wNMSQTFramedHorizontalCollarSeparation : GroupLaw (G × WallFrame frame) := WNPlane.projectLaw (G × WallFrame frame)
variable {seeds : List (Set (G × WallFrame frame))} (disc : Discrete seeds)
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (φ : Vertices seeds ≃ sites X o) [MulAction G (sites X o)]
variable (P : I → Subgroup G) (K : I → Type) [∀ i, MulAction (P i) (K i)]
variable (b : ∀ i, K i ↪ W) (C : FramedPrincipalCollars (Q:=WallFrame frame) disc P)
local notation "A" => (fun c => φ '' C.carrier c)
local notation "S" => (retainedCollarRead frame sign φ P K b)
local notation "site" => (groupSite disc)
local notation "base" => (fun i => Coset.mk (H:=P) i (QuotientGroup.mk 1))
variable (iso : ∀ x y, (metric X o).d (φ x) (φ y) = (regionDistance (principal seeds 1)).d x y)
variable (chartNat : ∀ (g : G) (x : Vertices seeds),
  φ ((framedPrincipalSliceAction (Q:=WallFrame frame) disc).smul g x) = g • φ x)

include frame disc in
omit [Fintype I] [MulAction G (sites X o)] [∀ i, MulAction (P i) (K i)] in
theorem retained_base_bank_reads_slice
    (present : ∀ w, framedDistinguishedCut frame sign w ∈ orbits seeds) (i : I) (k : K i) (g : G) :
    S (base i) k (φ (site ((g,1) : Γ))) = sign (b i k) g := by
  have read := retained_framed_read_on_port frame sign disc φ (retainedCollarBank P K b (base i))
    present k g
  have value : retainedCollarBank P K b (base i) k = b i k := by
    change inducedRepresentative (P i) (QuotientGroup.mk 1) • b i k = _
    rw [induced_representative_at_one, one_smul]
  exact read.trans (congrArg (fun w=>sign w g) value)

include frame disc in
omit [MulAction G W] in
theorem slice_group_site_moves (g h : G) :
    (framedPrincipalSliceAction (Q:=WallFrame frame) disc).smul g (site ((h,1) : Γ)) =
      site ((g*h,1) : Γ) := by
  apply Subtype.ext
  change translateChoice ((g,1) : Γ) (principal seeds ((h,1) : Γ)) =
    principal seeds ((g*h,1) : Γ)
  rw [translate_principal, Prod.mk_mul_mk, mul_one]

omit [Fintype I] in
theorem base_collar_fixed (i : I) (g : P i) : g.val • base i = base i := by
  apply (fixes_rep P i 1 g.val).mpr
  simpa only [inv_one,one_mul,mul_one] using g.property

omit [Fintype I] in
theorem retained_wall_move_at_base (i : I) (g : P i) (k : K i) :
    retainedCollarWallMove P K g.val (base i) k = g • k := by
  change inducedTransport (P i) g.val (QuotientGroup.mk 1) • k = g • k
  congr 1
  apply Subtype.ext
  have coset : g.val • (QuotientGroup.mk 1 : G ⧸ P i) = QuotientGroup.mk 1 :=
    coset_mk_inj P i (base_collar_fixed P i g)
  change (inducedRepresentative (P i) (g.val • QuotientGroup.mk 1))⁻¹ * g.val *
    inducedRepresentative (P i) (QuotientGroup.mk 1) = g.val
  rw [coset,induced_representative_at_one,inv_one,one_mul,mul_one]

include frame disc C iso chartNat in
omit [MulAction G W] [Fintype I] [Finite V] in
theorem framed_artin_base_collar_has_orbit_bank (i : I) :
    letI : MulAction (P i) (sites X o) := MulAction.compHom _ (P i).subtype
    HasOrbitBank (⊤ : Subgroup (P i)) (A (base i)) := by
  let _ : MulAction (P i) (sites X o) := MulAction.compHom _ (P i).subtype
  let centre (q : WallFrame frame) := φ (site ((1,q) : Γ))
  obtain ⟨R, near⟩ := C.near i
  refine MalnormalSpecialQuotients.finite_orbit_bank_of_bounded_centers (A (base i)) ?_ ?_
    (WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_metric_proper X o) centre R ?_
  · intro g x hx
    change g.val • x ∈ A (base i)
    rw [←base_collar_fixed P i g]
    exact (framed_chart_collar_moves disc φ chartNat P C g.val (base i) x).mpr hx
  · exact fun g x y => framed_chart_isometric_action disc φ iso chartNat g.val x y
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g, hg, q, distance⟩ := near x hx
    refine ⟨⟨g,hg⟩, q, ?_⟩
    change (metric X o).d (φ x) (g • centre q) ≤ R
    rw [←chartNat, iso]
    exact distance

include frame disc C iso chartNat in
set_option maxHeartbeats 2200000 in
theorem framed_collar_uniform_horizontal_separation
    (mapNat : ∀ i (h : P i) k, b i (h • k) = h.val • b i k)
    (natural : ∀ (g : G) w x, sign (g • w) (g*x) = sign w x)
    (present : ∀ w, framedDistinguishedCut frame sign w ∈ orbits seeds)
    (p : ∀ c : Coset P, K c.label ↪ PhysicalWall E)
    (reads : ∀ c k (x y : sites X o), S c k x ≠ S c k y ↔
      developedArtinSign (p c k) x ≠ developedArtinSign (p c k) y)
    (edgeProper : ∀ i r, {g : P i | (physicalSeparators
      (fun (w : K i) (g : P i) => sign (b i w) g.val) 1 g).ncard ≤ r}.Finite) :
    ∀ κ, ∃ cut, UniformHorizontalCut A (relativeArtinActive p) κ cut := by
  have atAll (g : G) (c : Coset P) (k : K c.label) (x : sites X o) :
      S (g • c) (retainedCollarWallMove P K g c k) (g • x) = S c k x :=
    retained_collar_read_equivariant frame sign disc φ P K b mapNat natural chartNat g c k x
  have baseCovers (c : Coset P) : ∃ (i : I) (g : G), g • base i = c := by
    obtain ⟨i,q⟩ := c
    obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
    refine ⟨i,g,?_⟩
    change Coset.mk i (QuotientGroup.mk (g*1)) = Coset.mk i (QuotientGroup.mk g)
    rw [mul_one]
  have inBase (i : I) B : ∃ R, ∀ x ∈ A (base i), ∀ y ∈ A (base i), R < (metric X o).d x y →
      B < (physicalSeparators (S (base i)) x y).ncard := by
    let _ : MulAction (P i) (sites X o) := MulAction.compHom _ (P i).subtype
    let root := φ (site ((1,1) : Γ))
    have finite (x y : sites X o) : (physicalSeparators (S (base i)) x y).Finite := by
      apply ((finitely_many_native_artin_separators (E:=E) x.val y.val).preimage
        (p (base i)).injective.injOn).subset
      exact fun w diff => (reads (base i) w x y).mp diff
    have move (h : P i) (w : K i) x : S (base i) (h • w) (h • x) = S (base i) w x := by
      have eq := atAll h.val (base i) w x
      have baseEq := base_collar_fixed P i h
      -- The first component of a tagged coset is fixed, so the wall parameters match.
      change S (h.val • base i) (retainedCollarWallMove P K h.val (base i) w) (h.val • x) = _ at eq
      rw [retained_wall_move_at_base P K i h w] at eq
      have only : ∀ c : Coset P, c = base i →
          ∀ (z : K c.label), HEq z (h • w) → S c z (h.val • x) = S (base i) (h • w) (h.val • x) := by
        rintro _ rfl z hz
        cases hz
        rfl
      exact (only _ baseEq _ (heq_of_eq rfl)).symm.trans eq
    have proper (r : ℕ) :
        {g : P i | (physicalSeparators (S (base i)) root (g • root)).ncard ≤ r}.Finite := by
      apply (edgeProper i r).subset
      intro g near
      have moved : g • root = φ (site ((g.val,1) : Γ)) := by
        change g.val • φ (site ((1,1) : Γ)) = _
        rw [←chartNat, slice_group_site_moves, mul_one]
      have read : physicalSeparators (S (base i)) root (g • root) =
          physicalSeparators (fun (w : K i) (g : P i) => sign (b i w) g.val) 1 g := by
        rw [moved]
        ext w
        change S (base i) w (φ (site ((1,1) : Γ))) ≠ S (base i) w (φ (site ((g.val,1) : Γ))) ↔
          sign (b i w) 1 ≠ sign (b i w) g.val
        exact Iff.of_eq (congrArg₂ (fun a b : Bool=>a≠b)
          (retained_base_bank_reads_slice frame sign disc φ P K b present i w 1)
          (retained_base_bank_reads_slice frame sign disc φ P K b present i w g.val))
      change (physicalSeparators (S (base i)) root (g • root)).ncard ≤ r at near
      change (physicalSeparators (fun (w : K i) (g : P i)=>sign (b i w) g.val) 1 g).ncard ≤ r
      exact read ▸ near
    let carrier := A (base i)
    have bank : HasOrbitBank (⊤ : Subgroup (P i)) carrier :=
      framed_artin_base_collar_has_orbit_bank frame disc φ P C iso chartNat i
    exact uniform_separation_in_carrier_of_group_orbit (G:=P i) (W:=K i) (D:=metric X o) (S (base i))
      move finite (fun g => framed_chart_isometric_action disc φ iso chartNat g.val) bank root proper B
  have strong := uniform_wall_separation_over_collar_translates (G:=G) (M:=metric X o) A base baseCovers
    (framed_chart_collar_moves disc φ chartNat P C) (framed_chart_isometric_action disc φ iso chartNat)
    (retainedCollarWallMove P K) S atAll inBase
  intro κ
  exact uniform_horizontal_cuts_of_exact_edge_reads A (relativeArtinActive p) p S reads
    (fun i w k => k ⟨w,rfl⟩) κ strong

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.framed_collar_uniform_horizontal_separation
