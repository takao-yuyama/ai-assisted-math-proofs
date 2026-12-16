import WellNestedWordProblem.CubicalGeometry.PeripheralProjection

/-! When an electric geodesic leaves a peripheral coset and never
uses an edge of that coset, the point of departure is uniformly
close in the ordinary metric to the nearest-point projection of the
far endpoint. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

private theorem radial_foot (u : Coset P) (a : Arc (wordDistance m)) (minim : Foot m u a.first a.last)
    (k : Nat) (hk : k≤a.n) : Foot m u (a.v k) a.last := by
  refine ⟨minim.1,?_⟩
  intro z hz
  have low := minim.2 z hz
  have t := (wordDistance m).triangle a.first (a.v k) z
  rw [a.endpoints] at low
  rw [a.from_first k hk] at t
  rw [a.to_last k hk]
  omega

theorem gate_projection [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃M : Nat,∀(u : Coset P) (b : TaggedArc m P),b.path.first∈carrier P u →
      (∀i,i<b.path.n → b.tag i≠some u) → ∀p,Foot m u b.path.last p → (wordDistance m).d b.path.first p≤M := by
  let O := wordDistance m
  let D := electricDistance m P
  have og := OrdinaryHyperbolicity.geodesic m
  have contract := contracting m P
  obtain ⟨R,track⟩ := ElectricTracking.tracks og (electric_geodesic m P) C (Q+1) hyp contract (electric_unit_bound m Q P qc)
  obtain ⟨B,step⟩ := projection_step C Q hyp qc am
  let A := 2*R+2*C
  let j := A+Q+3
  refine ⟨B*((j+A)+1),?_⟩
  intro u b start avoid p foot
  have ini (i) (hi : i≤b.path.n) : ElectricDetour m P u b.path.first (b.path.v i) i := by
    simpa [Arc.first] using b.fragment u 0 i (by omega) (fun k _ less => avoid k (by omega))
  by_cases short : b.path.n≤j
  · have cap := projection_walk B step u (ini _ le_rfl) (foot_self m u _ start) foot
    exact cap.trans (Nat.mul_le_mul_left _ (by omega))
  have valid : j≤b.path.n := by omega
  obtain ⟨main,v0,v1,_⟩ := og b.path.first b.path.last
  obtain ⟨leg,w0,w1,_⟩ := og b.path.last p
  obtain ⟨base,h0,h1,_⟩ := og b.path.first p
  obtain ⟨i,hi,near⟩ := WellNestedWordProblem.CubicalGeometry.Coning.reverse_tracks contract R main b.path v0 v1 (track main b.path v0 v1) j valid
  have radial : D.d b.path.first (b.path.v j)=j := b.path.from_first _ valid
  have target : ∃k≤leg.n,D.d (b.path.v j) (leg.v k)≤A := by
    rcases triangle_near C hyp main base leg (v0.trans h0.symm) (v1.trans w0.symm) (h1.trans w1.symm) i hi with
      ⟨k,hk,hit⟩|⟨k,hk,hit⟩
    · obtain ⟨q,mq,within⟩ := convex_coset m P Q qc u base (h0 ▸ start) (h1 ▸ foot.1) k hk
      have short_ := raw_short m P (x:=b.path.first) (y:=q) (Or.inr ⟨u,start,mq⟩)
      have h := (contract _ _).trans hit
      have v := (contract _ _).trans within
      have t := D.triangle (b.path.v j) (main.v i) (base.v k)
      have s := D.triangle (b.path.v j) (base.v k) q
      have e := D.triangle (b.path.v j) q b.path.first
      rw [D.symm (b.path.v j) b.path.first,D.symm q b.path.first] at e
      change D.d (b.path.v j) (main.v i)≤2*R at near
      change D.d (main.v i) (base.v k)≤2*C at h
      change D.d (base.v k) q≤Q at v
      change D.d b.path.first q≤1 at short_
      rw [radial] at e
      change 2*R+2*C+Q+3 ≤ D.d (b.path.v j) q + D.d b.path.first q at e
      omega
    · have e := (contract _ _).trans hit
      have t := D.triangle (b.path.v j) (main.v i) (leg.v k)
      change D.d (b.path.v j) (main.v i)≤2*R at near
      change D.d (main.v i) (leg.v k)≤2*C at e
      exact ⟨k,hk,(by dsimp [A]; omega)⟩
  obtain ⟨k,hk,hit⟩ := target
  obtain ⟨n,small,connector⟩ := far_link u start A (by rw [radial]; dsimp [j]; omega) hit
  have fp : Foot m u (leg.v k) p := w1 ▸ radial_foot u leg (w0 ▸ w1 ▸ foot) k hk
  have cap := projection_walk B step u (detour_join (ini j valid) connector) (foot_self m u _ start) fp
  exact cap.trans (Nat.mul_le_mul_left _ (by omega))

#print axioms gate_projection
end WellNestedWordProblem.CubicalGeometry.Depth
