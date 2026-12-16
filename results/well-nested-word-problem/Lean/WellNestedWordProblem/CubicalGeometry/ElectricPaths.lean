import WellNestedWordProblem.CubicalGeometry.PeripheralNeighborhoods
import WNGeometryPolygonTracking

/-! Ordinary geodesics joining the endpoints of electric detours are
tracked by the finitely many cosets traversed, plus one point per
ordinary edge. Edges in the forbidden tagged coset may not be used. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G}

def carrier (P : I → Subgroup G) (u : Coset P) : Set G := {z | representative P u.label z = u}

theorem convex_coset (m : Marking ev) (P : I → Subgroup G) (Q : Nat)
    (qc : ∀ i, IsQuasiconvex m (P i) Q) (c : Coset P) : SetConvex (wordDistance m) (carrier P c) Q := by
  let r := c.coset.out
  have eq : carrier P c = (r*·) '' (P c.label : Set G) := by
    ext x
    constructor
    · intro h
      have equal : (QuotientGroup.mk r : G ⧸ P c.label) = QuotientGroup.mk x :=
        (coset_mk_inj P c.label) ((own_rep P c).trans h.symm)
      exact ⟨r⁻¹*x,QuotientGroup.eq.mp equal,by simp⟩
    · rintro ⟨y,hy,rfl⟩
      exact (congrArg (Coset.mk c.label) (QuotientGroup.mk_mul_of_mem r hy)).trans (own_rep P c)
  rw [eq]
  exact translate m _ Q (qc c.label) r

def region (P : I → Subgroup G) : G ⊕ Coset P → Set G
  | .inl x => {x}
  | .inr c => carrier P c

def regions (P : I → Subgroup G) (s : List (G ⊕ Coset P)) : Set G :=
  {g | ∃ t ∈ s, g ∈ region P t}

def ElectricStep (m : Marking ev) (P : I → Subgroup G) (u : Coset P) (x y : G) :=
  (wordDistance m).d x y ≤ 1 ∨ ∃ v : Coset P, v ≠ u ∧ x ∈ carrier P v ∧ y ∈ carrier P v

inductive ElectricDetour (m : Marking ev) (P : I → Subgroup G) (u : Coset P) : G → G → Nat → Prop where
  | nil (x) : ElectricDetour m P u x x 0
  | cons {x y z n} (edge : ElectricStep m P u x y) (tail : ElectricDetour m P u y z n) :
      ElectricDetour m P u x z (n+1)

private theorem edge_tracks (m : Marking ev) (P : I → Subgroup G) (Q : Nat)
    (qc : ∀ i, IsQuasiconvex m (P i) Q) {u : Coset P} {x y : G} (edge : ElectricStep m P u x y) :
    ∃ t : G ⊕ Coset P, t ≠ .inr u ∧ ArcNear (wordDistance m) (region P t) x y (Q+1) := by
  rcases edge with small|⟨v,ne,hx,hy⟩
  · refine ⟨.inl x,by simp,?_⟩
    intro a a0 a1 i hi
    refine ⟨x,rfl,?_⟩
    have h := a.endpoints
    rw [a0,a1] at h
    rw [←a0,(wordDistance m).symm,a.from_first i hi]
    omega
  · refine ⟨.inr v,fun e => ne (Sum.inr.inj e),?_⟩
    intro a a0 a1 i hi
    obtain ⟨z,hz,close⟩ := convex_coset m P Q qc v a (a0 ▸ hx) (a1 ▸ hy) i hi
    exact ⟨z,hz,by omega⟩

theorem track_detour (m : Marking ev) (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (P : I → Subgroup G) (qc : ∀ i, IsQuasiconvex m (P i) Q) (u : Coset P) {x y : G} {n : Nat}
    (p : ElectricDetour m P u x y n) :
    ∃ s : List (G ⊕ Coset P), s.length = n+1 ∧ .inr u ∉ s ∧
      ArcNear (wordDistance m) (regions P s) x y (Q+1+2*C*n) := by
  induction p with
  | nil x =>
    refine ⟨[.inl x],rfl,by simp,?_⟩
    intro a a0 a1 i hi
    refine ⟨x,⟨.inl x,by simp,rfl⟩,?_⟩
    have h := a.endpoints
    rw [a0,a1,(wordDistance m).refl] at h
    rw [←a0,(wordDistance m).symm,a.from_first i hi]
    omega
  | @cons x y z n edge _ ih =>
    obtain ⟨t,ne,first⟩ := edge_tracks m P Q qc edge
    obtain ⟨s,len,away,rest⟩ := ih
    refine ⟨t::s,by simp [len],by simpa [away] using ne.symm,?_⟩
    rw [Nat.mul_succ,←Nat.add_assoc]
    apply join_near (OrdinaryHyperbolicity.geodesic m) C hyp _ x y z (Q+1+2*C*n)
    · intro a a0 a1 j hj
      obtain ⟨w,hw,dist⟩ := first a a0 a1 j hj
      exact ⟨w,⟨t,by simp,hw⟩,by omega⟩
    · intro a a0 a1 j hj
      obtain ⟨w,⟨t',ht,hw⟩,dist⟩ := rest a a0 a1 j hj
      exact ⟨w,⟨t',List.mem_cons_of_mem _ ht,hw⟩,dist⟩

#print axioms track_detour
end WellNestedWordProblem.CubicalGeometry.Depth
