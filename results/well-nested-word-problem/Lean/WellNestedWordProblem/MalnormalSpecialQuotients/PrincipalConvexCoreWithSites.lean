import WellNestedWordProblem.MalnormalSpecialQuotients.ActualDualCarrierFamilies
import WellNestedWordProblem.MalnormalSpecialQuotients.ChartCollarMetricTransfer

/-! A quasiconvex subgroup preserving a convex chamber has a
cocompact convex core in it. Finitely many prescribed chamber
sites can be included before taking the cubical hull. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T : Type} [GroupLaw G] {ev : T → G} {seeds : List (Set G)}
variable (disc : Discrete seeds)
local notation "D" => regionDistance (principal seeds 1)

theorem principal_chamber_has_convex_subgroup_core_with_sites
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
    (H : Subgroup G) (Q : ℕ) (qc : IsQuasiconvex m H Q)
    (A : Set (Vertices seeds)) (convex : Convex D A)
    (o : A) (F : Finset A) :
    letI := vertexAction disc
    H ≤ MulAction.stabilizer G A →
    ∃ B : Set (Vertices seeds), Convex D B ∧ B ⊆ A ∧ H ≤ MulAction.stabilizer G B ∧
      HasOrbitBank H B ∧ o.val ∈ B ∧ ∀ x ∈ F, x.val ∈ B := by
  classical
  let _ := vertexAction disc
  intro stable
  let root := o.val.val
  have conn (g : G) : (dualGraph seeds).Reachable root (translateChoice g root) :=
    o.val.property.symm.trans (g • o.val).property
  have finite := principal_ball_at_vertex_finite disc family stabs o.val
  obtain ⟨P,hit,_⟩ := finite_vertex_and_edge_orbit_pool disc family
  let reps := P.image Subtype.val
  have compact (x : Orientation seeds) (hx : (dualGraph seeds).Reachable root x) :
      ∃ g : G, translateChoice g x ∈ reps := by
    let z : Vertices seeds := ⟨x,o.val.property.trans hx⟩
    obtain ⟨g,hg⟩ := hit z
    exact ⟨g,Finset.mem_image.mpr ⟨g • z,hg,rfl⟩⟩
  have fixed : {g : G | translateChoice g root=root}.Finite := by
    apply (principal_metric_action_proper disc family stabs o.val 0).subset
    intro g hg
    have eq : g • o.val = o.val := Subtype.ext hg
    change (D).d o.val (g • o.val) ≤ 0
    rw [eq]
    exact ((D).refl o.val).le
  obtain ⟨radius,dense⟩ := orbit_dense root conn reps compact
  obtain ⟨L,lip⟩ := orbit_lipschitz m root conn
  obtain ⟨P,word⟩ := orbit_proper m root conn finite fixed (2*radius+1)
  obtain ⟨J,near⟩ := orbit_interval_close m H root C Q radius L P hyp qc conn dense lip word
  let R := F.sup (fun x => (D).d o.val x.val)
  let B : Set (Vertices seeds) := {x | x ∈ A ∧ contains (chunk H root R) x.val}
  have around (x : A) (close : (D).d o.val x.val ≤ R) : x.val ∈ B := by
    refine ⟨x.property,fun U all=>?_⟩
    exact ⟨x.val.val,⟨root,⟨1,translateChoice_one _⟩,o.val.property.symm.trans x.val.property,close⟩,all⟩
  have keeps (h : G) (inside : h ∈ H) (x : Vertices seeds) (atX : x ∈ B) : h • x ∈ B :=
    ⟨(stable inside : h • A = A) ▸ Set.smul_mem_smul_set atX.1,
      carry H (chunk H root R) (chunk_invariant H root R) ⟨h,inside⟩ atX.2⟩
  have invariant : H ≤ MulAction.stabilizer G B := by
    intro h inside
    change h • B = B
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact keeps h inside x hx
    · intro x hx
      exact ⟨h⁻¹ • x, keeps h⁻¹ (H.inv_mem inside) x hx, smul_inv_smul h x⟩
  obtain ⟨M,bound⟩ := bounded_thick_hull H root R J near (fun h=>conn h.val) finite
  let _ : MulAction H (Vertices seeds) := MulAction.compHom _ H.subtype
  have iso (h : H) (x y : Vertices seeds) : (D).d (h • x) (h • y) = (D).d x y :=
    translated_distance h.val (x.property.symm.trans y.property)
  have finiteD (x : Vertices seeds) r : {y | (D).d y x ≤ r}.Finite := by
    apply ((principal_ball_at_vertex_finite disc family stabs x r).preimage Subtype.val_injective.injOn).subset
    intro y hy
    exact ⟨x.property.symm.trans y.property, by
      rwa [SimpleGraph.dist_comm]⟩
  have close (x : Vertices seeds) (hx : x ∈ B) : ∃ (g : H) (j : Unit), (D).d x (g • o.val) ≤ M := by
    obtain ⟨_,⟨h,rfl⟩,_,le⟩ := bound x.val (o.val.property.symm.trans x.property) hx.2
    exact ⟨h,(),((D).symm ..).le.trans le⟩
  obtain ⟨I,fin,f,basis⟩ := MalnormalSpecialQuotients.finite_orbit_bank_of_bounded_centers B
    (fun h => keeps h.val h.property) iso finiteD (fun _ : Unit => o.val) M close
  have bank : HasOrbitBank H B := by
    refine ⟨I,fin,f,?_⟩
    rw [←basis]
    ext x
    exact ⟨fun ⟨i,g,eq⟩ => ⟨i,⟨g,Subgroup.mem_top _⟩,eq⟩,fun ⟨i,g,eq⟩ => ⟨i,g.val,eq⟩⟩
  refine ⟨B,?_,fun _ h=>h.1,invariant,bank,
    around o (((D).refl o.val).trans_le (Nat.zero_le R)),
    fun x hx => around x (Finset.le_sup (f:=fun x : A=>(D).d o.val x.val) hx)⟩
  intro x hx y hy z between
  refine ⟨convex x hx.1 y hy.1 z between,?_⟩
  intro U atU
  have incidence : Between x.val z.val y.val :=
    ⟨x.property.symm.trans z.property,z.property.symm.trans y.property,between⟩
  by_cases left : U∈x.val.chosen
  · exact hx.2 U left
  by_cases right : U∈y.val.chosen
  · exact hy.2 U right
  have face := z.val.contained atU
  exact ((z.val.opposite U face).mp (common_of_between incidence
    ⟨(x.val.opposite U face).mpr left,(y.val.opposite U face).mpr right⟩) atU).elim

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.principal_chamber_has_convex_subgroup_core_with_sites
