import WellNestedWordProblem.CubicalGeometry.ElectricProper
import WellNestedWordProblem.CubicalGeometry.ConedHyperbolicity

/-! The coned-off graph and its shortest-path metric for an arbitrary
finite family of quasiconvex subgroups. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G}

def RawEdge (m : Marking ev) (P : I → Subgroup G) (x y : G) :=
  (wordDistance m).d x y ≤ 1 ∨ ∃ c : Coset P, x ∈ carrier P c ∧ y ∈ carrier P c

def electricGraph (m : Marking ev) (P : I → Subgroup G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ RawEdge m P x y
  symm := ⟨by
    rintro x y ⟨ne,h|⟨c,hx,hy⟩⟩
    · exact ⟨ne.symm,Or.inl (by rwa [(wordDistance m).symm])⟩
    · exact ⟨ne.symm,Or.inr ⟨c,hy,hx⟩⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem electric_connected (m : Marking ev) (P : I → Subgroup G) : (electricGraph m P).Connected := by
  constructor
  intro x y
  obtain ⟨a,a0,a1,_⟩ := OrdinaryHyperbolicity.geodesic m x y
  have reach (i) (hi : i ≤ a.n) : (electricGraph m P).Reachable a.first (a.v i) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      apply (ih (by omega)).trans
      by_cases same : a.v i = a.v (i+1)
      · rw [same]
      · apply SimpleGraph.Adj.reachable
        exact ⟨same,Or.inl (by rw [a.iso _ _ (by omega) hi]; omega)⟩
  rw [←a0,←a1]
  exact reach _ (Nat.le_refl _)

noncomputable def electricDistance (m : Marking ev) (P : I → Subgroup G) : Distance G where
  d := (electricGraph m P).dist
  refl _ := SimpleGraph.dist_self
  symm _ _ := SimpleGraph.dist_comm
  triangle _ _ _ := (electric_connected m P).dist_triangle

theorem raw_short (m : Marking ev) (P : I → Subgroup G) {x y : G} (h : RawEdge m P x y) :
    (electricDistance m P).d x y ≤ 1 := by
  by_cases e : x=y
  · rw [e,(electricDistance m P).refl]; omega
  · exact (SimpleGraph.dist_eq_one_iff_adj.mpr (show (electricGraph m P).Adj x y from ⟨e,h⟩)).le

theorem short_raw (m : Marking ev) (P : I → Subgroup G) {x y : G} (h : (electricDistance m P).d x y ≤ 1) :
    RawEdge m P x y := by
  by_cases e : x=y
  · exact Or.inl (by rw [e,(wordDistance m).refl]; omega)
  · have nz : (electricGraph m P).dist x y ≠ 0 := fun zero => e ((electric_connected m P).dist_eq_zero_iff.mp zero)
    change (electricGraph m P).dist x y ≤ 1 at h
    exact (SimpleGraph.dist_eq_one_iff_adj.mp (by omega : (electricGraph m P).dist x y = 1)).2

theorem contracting (m : Marking ev) (P : I → Subgroup G) (x y : G) :
    (electricDistance m P).d x y ≤ (wordDistance m).d x y := by
  obtain ⟨a,a0,a1,an⟩ := OrdinaryHyperbolicity.geodesic m x y
  have cap (i) (hi : i ≤ a.n) : (electricDistance m P).d a.first (a.v i) ≤ i := by
    induction i with
    | zero => exact ((electricDistance m P).refl _).le
    | succ i ih =>
      have prev := ih (by omega)
      have edge := raw_short m P (x := a.v i) (y := a.v (i+1)) (Or.inl (by rw [a.iso _ _ (by omega) hi]; omega))
      have tri := (electricDistance m P).triangle a.first (a.v i) (a.v (i+1))
      omega
  rw [←an,←a0,←a1]
  exact cap _ (Nat.le_refl _)

theorem electric_geodesic (m : Marking ev) (P : I → Subgroup G) : Geodesic (electricDistance m P) := by
  intro x y
  let X := electricGraph m P
  have conn := electric_connected m P
  obtain ⟨p,len⟩ := conn.exists_walk_length_eq_dist x y
  let a : Arc (electricDistance m P) := {
    n := p.length
    v := p.getVert
    iso := by
      intro i j ij jn
      have low := SimpleGraph.dist_le (p.take i)
      have high := SimpleGraph.dist_le (p.drop j)
      have mid := SimpleGraph.dist_le ((p.drop i).take (j-i))
      rw [p.take_length] at low
      rw [p.drop_length] at high
      rw [SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_getVert,Nat.add_sub_of_le ij] at mid
      have u := conn.dist_triangle (u:=x) (v:=p.getVert i) (w:=p.getVert j)
      have v := conn.dist_triangle (u:=x) (v:=p.getVert j) (w:=y)
      change (electricGraph m P).dist (p.getVert i) (p.getVert j) = j-i
      omega }
  exact ⟨a,p.getVert_zero,p.getVert_length,len⟩

theorem electric_unit_bound (m : Marking ev) (Q : Nat) (P : I→Subgroup G) (qc : ∀i,IsQuasiconvex m (P i) Q) :
    ∀a : Arc (wordDistance m),(electricDistance m P).d a.first a.last≤1 → ∀i≤a.n,
      (electricDistance m P).d a.first (a.v i)≤Q+1 := by
  intro a near i hi
  rcases short_raw m P near with small|⟨c,h0,h1⟩
  · have le := contracting m P a.first (a.v i)
    rw [a.from_first i hi] at le
    rw [a.endpoints] at small
    omega
  · obtain ⟨z,hz,dist⟩ := convex_coset m P Q qc c a h0 h1 i hi
    have same := raw_short m P (x:=a.first) (y:=z) (Or.inr ⟨c,h0,hz⟩)
    have close := (contracting m P (a.v i) z).trans dist
    have tri := (electricDistance m P).triangle a.first z (a.v i)
    rw [(electricDistance m P).symm z (a.v i)] at tri
    omega

theorem coned_hyperbolic (m : Marking ev) (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (P : I → Subgroup G) (qc : ∀ i, IsQuasiconvex m (P i) Q) :
    ∃ K, Rips.FourPoint (electricDistance m P) K := by
  exact WellNestedWordProblem.CubicalGeometry.Coning.four_point (OrdinaryHyperbolicity.geodesic m) (electric_geodesic m P) C (Q+1) hyp (contracting m P) (electric_unit_bound m Q P qc)

#print axioms coned_hyperbolic
end WellNestedWordProblem.CubicalGeometry.Depth
