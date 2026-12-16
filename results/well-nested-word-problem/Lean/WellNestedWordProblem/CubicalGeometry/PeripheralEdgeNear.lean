import WellNestedWordProblem.CubicalGeometry.PeripheralGates
import WellNestedWordProblem.CubicalGeometry.FillingApproaches

/-! A long peripheral edge on a relative geodesic joining two
points of a quasiconvex subset has both endpoints uniformly close
to that subset in the ordinary word metric. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}

theorem TaggedArc.unique_tag (a : TaggedArc m P) (u : Coset P) {i j : Nat} (hi : i<a.path.n) (hj : j<a.path.n)
    (atI : a.tag i=some u) (atJ : a.tag j=some u) : i=j := by
  have aI := a.step i hi
  have aJ := a.step j hj
  rw [atI] at aI
  rw [atJ] at aJ
  by_contra ne
  rcases lt_or_gt_of_ne ne with less|more
  · have d := raw_short m P (Or.inr ⟨u,aI.1,aJ.2⟩)
    rw [a.path.iso i (j+1) (by omega) hj] at d
    omega
  · have d := raw_short m P (Or.inr ⟨u,aJ.1,aI.2⟩)
    rw [a.path.iso j (i+1) (by omega) hi] at d
    omega

theorem TaggedArc.edge_feet (M : Nat) (gate : ∀(u : Coset P) (b : TaggedArc m P),b.path.first∈carrier P u →
    (∀i,i<b.path.n → b.tag i≠some u) → ∀p,Foot m u b.path.last p → (wordDistance m).d b.path.first p≤M)
    (a : TaggedArc m P) (u : Coset P) (i : Nat) (hi : i<a.path.n) (tag : a.tag i=some u)
    {p q : G} (start : Foot m u a.path.first p) (finish : Foot m u a.path.last q) :
    (wordDistance m).d (a.path.v i) p≤M ∧ (wordDistance m).d (a.path.v (i+1)) q≤M := by
  have edge := a.step i hi
  rw [tag] at edge
  have avoid : (a.front i hi.le).avoids u := by
    intro k hk equ
    change k < i at hk
    exact (Nat.ne_of_lt hk) (a.unique_tag u (by omega) hi equ tag)
  have left := gate u (a.front i hi.le).reverse (by simpa using edge.1)
    ((a.front i hi.le).avoids_reverse u avoid) p (by simpa using start)
  have right := gate u (a.back (i+1) hi) (by simpa using edge.2) (by
    intro k hk equ
    change k<a.path.n-(i+1) at hk
    change a.tag ((i+1)+k)=some u at equ
    have same := a.unique_tag u (by omega) hi equ tag
    omega) q (by simpa using finish)
  simpa using And.intro left right

theorem peripheral_edge_near [Fintype I] (C Q S : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,IsQuasiconvex m (P i) Q)
    (am : ∀i j (r : G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈P i) :
    ∃B R : Nat,∀(U : Set G),SetConvex (wordDistance m) U S → ∀(a : TaggedArc m P),a.path.first∈U → a.path.last∈U →
    ∀(u : Coset P) (i : Nat),i<a.path.n → a.tag i=some u → B<(wordDistance m).d (a.path.v i) (a.path.v (i+1)) →
    (∃x∈U,(wordDistance m).d (a.path.v i) x≤R) ∧ (∃y∈U,(wordDistance m).d (a.path.v (i+1)) y≤R) := by
  let O := wordDistance m
  obtain ⟨M,gate⟩ := gate_projection C Q hyp qc am
  refine ⟨2*M+2*(Q+8*C+1),M+(Q+12*C+S+1),?_⟩
  intro U convex a src dst u i hi tag long
  obtain ⟨p,hp⟩ := foot_exists m u a.path.first
  obtain ⟨q,hq⟩ := foot_exists m u a.path.last
  obtain ⟨left,right⟩ := a.edge_feet M gate u i hi tag hp hq
  have big : 2*(Q+8*C+1)≤O.d p q := by
    have l := O.triangle (a.path.v i) p q
    have r := O.triangle (a.path.v i) q (a.path.v (i+1))
    rw [O.symm q (a.path.v (i+1))] at r
    change O.d (a.path.v i) p≤M at left
    change O.d (a.path.v (i+1)) q≤M at right
    change _<O.d (a.path.v i) (a.path.v (i+1)) at long
    omega
  obtain ⟨x,hx,bx⟩ := projected_near (OrdinaryHyperbolicity.geodesic m) C hyp _ U Q S (convex_coset m P Q qc u) convex
    p q _ _ hp.1 hq.1 src dst hp.2 hq.2 big
  obtain ⟨y,hy,by_⟩ := projected_near (OrdinaryHyperbolicity.geodesic m) C hyp _ U Q S (convex_coset m P Q qc u) convex
    q p _ _ hq.1 hp.1 dst src hq.2 hp.2 (by rwa [O.symm])
  exact ⟨⟨x,hx,(O.triangle _ p x).trans (Nat.add_le_add left bx)⟩,
    ⟨y,hy,(O.triangle _ q y).trans (Nat.add_le_add right by_)⟩⟩

#print axioms peripheral_edge_near
end WellNestedWordProblem.CubicalGeometry.Depth
