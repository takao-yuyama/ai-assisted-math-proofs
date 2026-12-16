import WNGeometryPolygonTracking
import WNGeometryCombinationAmalgam

/-! Uniform ordinary quasiconvexity estimates on cosets of factors
and on a core of deep alternating syllables. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.BrokenGeodesic
variable {G T : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

private theorem sum_bound (xs : List Nat) {k} (h:k∈xs) : k≤xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · have := ih h; simp; omega

/-- The finite quotient yields a uniform ordinary distance between the
peripheral and its finite-index subgroup. -/
theorem finite_index_near (m : Marking ev) (J : Subgroup G) (J₀ : Subgroup J) [J₀.FiniteIndex] :
    ∃ R,∀j∈J,∃k∈J₀.map J.subtype,(wordDistance m).d j k≤R := by
  classical
  let _ := Fintype.ofFinite (J ⧸ J₀)
  let all : List (J ⧸ J₀) := Finset.univ.toList
  let radius := (all.map (fun t => m.norm.len t.out.val)).sum
  refine ⟨radius,?_⟩
  intro j hj
  let v : J := ⟨j,hj⟩
  let q : J ⧸ J₀ := ↑(v⁻¹)
  have cos : q.out⁻¹*v⁻¹∈J₀ := QuotientGroup.leftRel_apply.mp (Quotient.exact q.out_eq)
  have member : v*q.out∈J₀ := by simpa using J₀.inv_mem cos
  refine ⟨(v*q.out).val,⟨v*q.out,member,rfl⟩,?_⟩
  have off := MullerSchupp.CenterGeometry.dist_offset m.norm j q.out.val
  change (wordDistance m).d j (j*q.out.val)=m.norm.len q.out.val at off
  rw [show (v*q.out).val=j*q.out.val by rfl,off]
  exact sum_bound _ (List.mem_map.mpr ⟨q,by simp [all],rfl⟩)

/-- A geodesic with ends on one coset stays near the target subgroup
when its base belongs to that subgroup and the factor is nearby. -/
theorem coset_link (m : Marking ev) (J S : Subgroup G) (Q R : Nat) (qc : IsQuasiconvex m J Q)
    (near : ∀j∈J,∃s∈S,(wordDistance m).d j s≤R) (g : G) (hg:g∈S)
    (u v : G) (hu:u∈J) (hv:v∈J) : ArcNear (wordDistance m) S (g*u) (g*v) (Q+R) := by
  intro a a0 a1 i hi
  have qt := translate m (J : Set G) Q qc g
  obtain ⟨z,⟨j,hj,rfl⟩,dz⟩ := qt a ⟨u,hu,a0.symm⟩ ⟨v,hv,a1.symm⟩ i hi
  obtain ⟨s,hs,ds⟩ := near j hj
  change (wordDistance m).d (a.v i) (g*j)≤Q at dz
  have shift := MullerSchupp.CenterGeometry.dist_translate m.norm g j s
  change (wordDistance m).d (g*j) (g*s)=(wordDistance m).d j s at shift
  refine ⟨g*s,S.mul_mem hg hs,?_⟩
  have tr := (wordDistance m).triangle (a.v i) (g*j) (g*s)
  omega

theorem arc_mono {V : Type} {D:Distance V} {S:Set V} {a b:V} {R Q:Nat}
    (h : ArcNear D S a b R) (inc:R≤Q) : ArcNear D S a b Q := by
  intro p p0 p1 i hi
  obtain ⟨z,s,r⟩ := h p p0 p1 i hi
  exact ⟨z,s,r.trans inc⟩

/-- Every ordinary geodesic from 1 to an arbitrarily long alternating
product of sufficiently deep peripheral syllables uniformly follows
the generated subgroup. -/
theorem alternating_near (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H J K : Subgroup G) {P Q W loss : Nat} (qh : IsQuasiconvex m H P) (qj : IsQuasiconvex m J Q)
    (near : ∀j∈J,∃k∈K,(wordDistance m).d j k≤W)
    (j h l r : Nat→G) (memJ : ∀i,j i∈K ∧ j i∈J) (memH : ∀i,h i∈H)
    (memL : ∀i,l i∈J) (split : ∀i,j i=l i*r i)
    (straight : ∀i,m.norm.len (l i)+m.norm.len (r i)≤m.norm.len (j i)+2*Q)
    (deepL : ∀i,loss+2*Q+4*C+10≤m.norm.len (l i))
    (deepR : ∀i,loss+2*Q+4*C+10≤m.norm.len (r i))
    (mix : ∀i,m.norm.len (r i)+m.norm.len (h i)+m.norm.len (l (i+1))≤m.norm.len (r i*h i*l (i+1))+loss)
    (n : Nat) (nz : 0<n) :
    ArcNear (wordDistance m) (H⊔K : Subgroup G) 1 (bases j h n) (max P (Q+W)+6*Q+24*C) := by
  let D := wordDistance m
  let S := H⊔K
  let B := max P (Q+W)
  have hs : H≤S := le_sup_left
  have ks : K≤S := le_sup_right
  let x := bases j h
  let o := fun i => x i*l i
  let y := fun i => x i*j i
  have hx (i) : x i∈S := by
    induction i with
    | zero => exact S.one_mem
    | succ i ih => exact S.mul_mem (S.mul_mem ih (ks (memJ i).1)) (hs (memH i))
  have hy (i) : y i∈S := S.mul_mem (hx i) (ks (memJ i).1)
  have jlink (g) (hg:g∈S) (u v) (hu:u∈J) (hv:v∈J) : ArcNear D S (g*u) (g*v) B :=
    arc_mono (coset_link m J S Q W qj (fun j hj => by obtain ⟨s,mem,h⟩ := near j hj; exact ⟨s,ks mem,h⟩) g hg u v hu hv) (Nat.le_max_right ..)
  have hlink (g) (hg:g∈S) (u v) (hu:u∈H) (hv:v∈H) : ArcNear D S (g*u) (g*v) B :=
    arc_mono (coset_link m H S P 0 qh (fun h hh => ⟨h,hs hh,by rw [D.refl]⟩) g hg u v hu hv)
      (by change P+0≤max P (Q+W); simp)
  have links (i) : ArcNear D S (o i) (o (i+1)) (B+4*C) := by
    have e := jlink (x i) (hx i) (l i) (j i) (memL i) (memJ i).2
    have f := hlink (y i) (hy i) 1 (h i) H.one_mem (memH i)
    simp only [mul_one] at f
    have g := jlink (x (i+1)) (hx _) 1 (l (i+1)) J.one_mem (memL _)
    simp only [mul_one] at g
    have ef := join_near (OrdinaryHyperbolicity.geodesic m) C hyp S (o i) (y i) (x (i+1)) B e f
    exact arc_mono (join_near (OrdinaryHyperbolicity.geodesic m) C hyp S _ _ _ _ ef (arc_mono g (by omega))) (by omega)
  obtain ⟨turns,gaps⟩ := alternating_conditions m C hyp loss Q j h l r split straight deepL deepR mix n
  have centered (i) (hi:i≤n) : D.d (o 0) (o i)+D.d (o i) (o n)≤D.d (o 0) (o n)+(2*Q+4*C) := by
    cases i with
    | zero => rw [D.refl]; omega
    | succ i =>
      have e := interior_excess C hyp o (fun _ => 2*Q+2*C) n turns gaps i (by omega)
      change D.d (o 0) (o (i+1))+D.d (o (i+1)) (o n)≤D.d (o 0) (o n)+(2*Q+2*C)+2*C at e
      omega
  have core := chain_near (OrdinaryHyperbolicity.geodesic m) C hyp S o n (2*Q+4*C) (B+4*C) nz centered (fun i _ => links i)
  have start : ArcNear D S 1 (o 0) B := by simpa only [x,o,bases,mul_one] using jlink 1 S.one_mem 1 (l 0) J.one_mem (memL 0)
  have endp : ArcNear D S (o n) (x n) B := by simpa [o] using jlink (x n) (hx n) (l n) 1 (memL n) J.one_mem
  let bound := (B+4*C)+3*(2*Q+4*C+C)+C
  have cap : B≤bound := by dsimp [bound]; omega
  have first := join_near (OrdinaryHyperbolicity.geodesic m) C hyp S 1 (o 0) (o n) bound (arc_mono start cap) core
  exact arc_mono (join_near (OrdinaryHyperbolicity.geodesic m) C hyp S _ _ _ _ first (arc_mono endp (by omega)))
    (by dsimp [B,bound]; omega)

#print axioms alternating_near
end WellNestedWordProblem.Geometry.Quasiconvex
