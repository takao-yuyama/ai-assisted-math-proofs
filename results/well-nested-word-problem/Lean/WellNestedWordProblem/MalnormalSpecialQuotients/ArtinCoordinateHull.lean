import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinUniqueMedian
import WellNestedWordProblem.MalnormalSpecialQuotients.FreeTreeFork

/-! The cubical hull of an interval-quasiconvex subset is
contained in its |L|D-neighbourhood, where L is the generator
set and D is its quasiconvexity constant. The same definition
works for all vertex orbits in any finite local development. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section
variable {L:Type} [Fintype L] (E:L→L→Prop)
def interval (x m z:Artin E):Prop:=dist E x m+dist E m z=dist E x z
def branch (a:L) (x m z:Artin E):Prop:=coordDist E a x m+coordDist E a m z=coordDist E a x z
def hull (S:Set (Artin E)):Set (Artin E):={v|∀a y,∃z∈S,branch E a y v z}

theorem in_hull (S:Set (Artin E)) {x:Artin E} (h:x∈S):x∈hull E S:=by
  classical
  exact fun a y=>⟨x,h,by simp [branch,coordDist]⟩

theorem branch_fork (a:L) (x v z y:Artin E) (h:branch E a x v z):
    branch E a y v x ∨ branch E a y v z:=by
  classical
  exact FreeTree.fork (coord E a x) (coord E a v) (coord E a z) (coord E a y) h

theorem branch_extend (a:L) (y v x z:Artin E) (h:branch E a y v x) (k:branch E a y x z):branch E a y v z:=by
  unfold branch at *
  have l:=coordinate_triangle E a v x z
  have r:=coordinate_triangle E a y v z
  omega

theorem convex (S:Set (Artin E)) {x z:Artin E} (hx:x∈hull E S) (hz:z∈hull E S)
    (v:Artin E) (h:interval E x v z):v∈hull E S:=by
  intro a y
  rcases branch_fork E a x v z y (coordinate_between E _ _ _ h a) with left|right
  · obtain ⟨w,hw,ew⟩:=hx a y
    exact ⟨w,hw,branch_extend E a y v x w left ew⟩
  · obtain ⟨w,hw,ew⟩:=hz a y
    exact ⟨w,hw,branch_extend E a y v z w right ew⟩

theorem nearest (S:Set (Artin E)) (D:Nat)
    (qc:∀y∈S,∀z∈S,∀u,interval E y u z→∃b∈S,dist E u b≤D)
    (v:Artin E) (hv:v∈hull E S) (y:Artin E) (hy:y∈S) (min_:∀b∈S,dist E v y≤dist E v b):
    dist E v y≤Fintype.card L*D:=by
  classical
  have rv (a b:Artin E):dist E a b=dist E b a:=(wordMetric E).symm _ _
  have bound (a:L):coordDist E a y v≤D:=by
    obtain ⟨z,hz,h⟩:=hv a y
    obtain ⟨m,zm,yz,yv⟩:=median_exists E v z y
    have along:interval E y m z:=by unfold interval;rw [rv y m];omega
    obtain ⟨b,hb,mb⟩:=qc y hy z hz m along
    have near:dist E y m≤D:=by
      have minY:=min_ b hb
      have triangle:dist E v b≤dist E v m+dist E m b:=(wordMetric E).triangle _ _ _
      rw [rv v y,rv v m,rv y m] at *
      omega
    have same:branch E a y m v:=coordinate_between E y m v (by change dist E y m+dist E m v=dist E y v;rw [rv y m];omega) a
    have other:branch E a v m z:=coordinate_between E v m z (by change dist E v m+dist E m z=dist E v z;rw [rv v m,rv v z];omega) a
    have middle:branch E a y m z:=coordinate_between E _ _ _ along a
    have med:coordDist E a m v=0:=by
      unfold branch at *
      rw [coord_symm E a v m] at other
      omega
    unfold branch at same
    rw [med,Nat.add_zero] at same
    rw [←same]
    have small:coordDist E a y m≤∑b:L,coordDist E b y m:=Finset.single_le_sum_of_canonicallyOrdered (f:=fun b:L=>coordDist E b y m) (Finset.mem_univ a)
    exact small.trans ((sum_coordinates E y m).le.trans near)
  rw [rv v y,←show ∑a:L,coordDist E a y v=dist E y v from sum_coordinates E y v]
  exact (Finset.sum_le_sum fun a _=>bound a).trans (by simp)

theorem bounded_hull (S:Set (Artin E)) (ne:S.Nonempty) (D:Nat)
    (qc:∀y∈S,∀z∈S,∀u,interval E y u z→∃b∈S,dist E u b≤D):
    ∀v∈hull E S,∃y∈S,dist E v y≤Fintype.card L*D:=by
  classical
  intro v hv
  let occurs (n:Nat):Prop:=∃y∈S,dist E v y=n
  have ex:∃n,occurs n:=⟨_,ne.choose,ne.choose_spec,rfl⟩
  obtain ⟨y,hy,e⟩:=Nat.find_spec ex
  exact ⟨y,hy,nearest E S D qc v hv y hy (fun b hb=>e ▸ Nat.find_min' ex ⟨b,hb,rfl⟩)⟩

#print axioms bounded_hull
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
