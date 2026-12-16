import WellNestedWordProblem.CubicalGeometry.RadialDetours
import WNGeometryCosetProjection

/-! Nearest-point projection to a peripheral coset is uniformly
Lipschitz along electric paths avoiding that coset, in the ordinary
word distance on the target. The bound is independent of the coset. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

def Foot (m : Marking ev) (u : Coset P) (x p : G) : Prop :=
  p∈carrier P u ∧ ∀z∈carrier P u,(wordDistance m).d x p≤(wordDistance m).d x z

theorem foot_exists (m : Marking ev) (u : Coset P) (x : G) : ∃p,Foot m u x p :=
  nearest _ ⟨u.coset.out,own_rep P u⟩ x

theorem foot_self (m : Marking ev) (u : Coset P) (p : G) (hp : p∈carrier P u) : Foot m u p p :=
  ⟨hp,fun _ _ => ((wordDistance m).refl _).le.trans (Nat.zero_le _)⟩

private theorem short_foot (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q) (u : Coset P) {x y p q : G}
    (hp : Foot m u x p) (hq : Foot m u y q) (edge : (wordDistance m).d x y≤1) :
    (wordDistance m).d p q≤2*(Q+12*C+2)+1 := by
  let O := wordDistance m
  let S : Set G := {x,y}
  have small (s t : G) (hs : s∈S) (ht : t∈S) : O.d s t≤1 := by
    rcases (show s=x ∨ s=y from hs) with rfl|rfl <;> rcases (show t=_ ∨ t=_ from ht) with rfl|rfl
    · simp [O.refl]
    · exact edge
    · exact (O.symm ..).trans_le edge
    · simp [O.refl]
  have convex : SetConvex O S 1 := by
    intro a start finish i hi
    refine ⟨a.first,start,?_⟩
    rw [O.symm,a.from_first i hi]
    exact hi.trans (a.endpoints ▸ small _ _ start finish)
  by_cases big : 2*(Q+8*C+1)≤O.d p q
  · obtain ⟨s,hs,ds⟩ := projected_near (OrdinaryHyperbolicity.geodesic m) C hyp _ S Q 1
      (convex_coset m P Q qc u) convex p q x y hp.1 hq.1 (Or.inl rfl) (Or.inr rfl) hp.2 hq.2 big
    obtain ⟨t,ht,dt⟩ := projected_near (OrdinaryHyperbolicity.geodesic m) C hyp _ S Q 1
      (convex_coset m P Q qc u) convex q p y x hq.1 hp.1 (Or.inr rfl) (Or.inl rfl) hq.2 hp.2 (by rwa [O.symm])
    have l := O.triangle p s t
    have r := O.triangle p t q
    rw [O.symm t q] at r
    have st := small s t hs ht
    change O.d p s≤_ at ds; change O.d q t≤_ at dt; change O.d p q≤_
    omega
  · change O.d p q≤_; omega

theorem projection_step [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃B : Nat,∀(u : Coset P) {x y p q : G}, Foot m u x p → Foot m u y q →
      ElectricStep m P u x y → (wordDistance m).d p q≤B := by
  let O := wordDistance m
  let R := Q+12*C+Q+1
  obtain ⟨M,overlap⟩ := bounded_neighborhoods m P am R
  refine ⟨max M (2*(Q+12*C+2)+1),?_⟩
  intro u x y p q hp hq edge
  rcases edge with short|⟨v,ne,hx,hy⟩
  · exact (short_foot C Q hyp qc u hp hq short).trans (Nat.le_max_right ..)
  by_cases long : 2*(Q+8*C+1)≤O.d p q
  · have a := projected_near (OrdinaryHyperbolicity.geodesic m) C hyp _ _ Q Q
      (convex_coset m P Q qc u) (convex_coset m P Q qc v) p q x y hp.1 hq.1 hx hy hp.2 hq.2 long
    have b := projected_near (OrdinaryHyperbolicity.geodesic m) C hyp _ _ Q Q
      (convex_coset m P Q qc u) (convex_coset m P Q qc v) q p y x hq.1 hp.1 hy hx hq.2 hp.2 (by rwa [O.symm])
    exact (overlap u v ne.symm p q ⟨p,hp.1,(O.refl _).le.trans (Nat.zero_le _)⟩ a
      ⟨q,hq.1,(O.refl _).le.trans (Nat.zero_le _)⟩ b).trans (Nat.le_max_left ..)
  · apply Nat.le_trans _ (Nat.le_max_right ..)
    change O.d p q≤_
    omega

theorem projection_walk (B : Nat) (step : ∀(u : Coset P) {x y p q : G},Foot m u x p → Foot m u y q →
    ElectricStep m P u x y → (wordDistance m).d p q≤B) (u : Coset P) {x y : G} {n : Nat}
    (path : ElectricDetour m P u x y n) {p q : G} (hp : Foot m u x p) (hq : Foot m u y q) :
    (wordDistance m).d p q≤B*(n+1) := by
  induction path generalizing p with
  | nil x => simpa using step u hp hq (Or.inl (((wordDistance m).refl x).le.trans (by omega)))
  | @cons x y z n edge tail ih =>
    obtain ⟨w,hw⟩ := foot_exists m u y
    have one := step u hp hw edge
    have rest := ih hw hq
    have t := (wordDistance m).triangle p w q
    rw [Nat.mul_succ]; omega

#print axioms projection_step
#print axioms projection_walk
end WellNestedWordProblem.CubicalGeometry.Depth
