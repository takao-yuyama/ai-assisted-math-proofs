import WNGeometryPeripheralSubgroups

/-! A double junction through an element of H retains the lengths of both
peripheral factors, uniformly even for short elements of H. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore
variable {G T : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

private theorem dist_one (m : Marking ev) (x:G) : (wordDistance m).d 1 x=m.norm.len x := by
  change m.norm.len ((1:G)⁻¹*x)=m.norm.len x; simp

private theorem inverse_len (m : Marking ev) (x:G) : m.norm.len x⁻¹=m.norm.len x := m.norm.inverse x

private theorem mult_len (m : Marking ev) (x y:G) : m.norm.len (x*y)≤m.norm.len x+m.norm.len y := m.norm.mult x y

private theorem offset (m : Marking ev) (x y:G) : (wordDistance m).d x (x*y)=m.norm.len y :=
  MullerSchupp.CenterGeometry.dist_offset m.norm x y

private theorem shift_right (m : Marking ev) (x y:G) : (wordDistance m).d (x*y) x=m.norm.len y := by
  rw [(wordDistance m).symm,offset]

theorem conjugate_subgroup (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (J : Subgroup G) {Q:Nat} (qc : IsQuasiconvex m J Q) (g:G) :
    IsQuasiconvex m (J.map (MulAut.conj g).toMonoidHom) (Q+4*m.norm.len g+C) := by
  let D := wordDistance m
  have s := translate m (J : Set G) Q qc g
  apply hausdorff (OrdinaryHyperbolicity.geodesic m) C hyp ((g*·) '' (J : Set G))
    (J.map (MulAut.conj g).toMonoidHom : Subgroup G) Q (m.norm.len g) s
  · rintro _ ⟨j,hj,rfl⟩
    refine ⟨g*j,⟨j,hj,rfl⟩,?_⟩
    change D.d ((g*j)*g⁻¹) (g*j)≤m.norm.len g
    rw [shift_right,inverse_len]
  · rintro _ ⟨j,hj,rfl⟩
    refine ⟨g*j*g⁻¹,⟨j,hj,rfl⟩,?_⟩
    change D.d (g*j) ((g*j)*g⁻¹)≤m.norm.len g
    rw [offset,inverse_len]

private theorem angle (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H J : Subgroup G) [Finite (H⊓J : Subgroup G)] {r s : Nat}
    (qh : IsQuasiconvex m H r) (qj : IsQuasiconvex m J s) :
    ∃B,∀h∈H,∀j∈J,m.norm.len h+m.norm.len j≤m.norm.len (h*j)+B := by
  obtain ⟨B,b⟩ := bounded_cancellation m C hyp H J qh qj
  refine ⟨B,?_⟩
  intro h hh j hj
  have e := b h⁻¹ (H.inv_mem hh) j hj
  rw [dist_one,dist_one,inverse_len] at e
  change m.norm.len h+m.norm.len j ≤ m.norm.len ((h⁻¹)⁻¹*j)+B at e
  simpa using e

omit [GroupLaw G] in
private theorem finite_max (xs : List G) (A : G→Prop) (test : G→Nat→Prop)
    (all : ∀x∈xs,A x → ∃k,test x k) (mono : ∀x p q,p≤q → test x p → test x q) :
    ∃K,∀x∈xs,A x→test x K := by
  classical
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨q,tail⟩ := ih (fun y hy => all y (by simp [hy]))
    by_cases hx : A x
    · obtain ⟨p,head⟩ := all x (by simp) hx
      refine ⟨max p q,?_⟩
      rintro y hy ha
      rcases List.mem_cons.mp hy with rfl|hy
      · exact mono _ _ _ (Nat.le_max_left ..) head
      · exact mono _ _ _ (Nat.le_max_right ..) (tail y hy ha)
    · refine ⟨q,?_⟩
      rintro y hy ha
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (hx ha).elim
      · exact tail y hy ha

/-- For J almost malnormal and H,J quasiconvex with finite intersection,
the cancellation along J-H-J is uniformly bounded when the middle
factor lies outside J. The outside factors may be arbitrarily short. -/
theorem double_junction (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H J : Subgroup G) [Finite (H⊓J : Subgroup G)] {r s : Nat}
    (qh : IsQuasiconvex m H r) (qj : IsQuasiconvex m J s)
    (malnormal : ∀ h, h∉J → Finite (J⊓J.map (MulAut.conj h).toMonoidHom : Subgroup G)) :
    ∃ K, ∀h∈H,h∉J → ∀u∈J,∀v∈J,
      m.norm.len u + m.norm.len h + m.norm.len v ≤ m.norm.len (u*h*v)+K := by
  classical
  obtain ⟨B,angleHJ⟩ := angle m C hyp H J qh qj
  have angleJH (u h:G) (hu:u∈J) (hh:h∈H) : m.norm.len u+m.norm.len h≤m.norm.len (u*h)+B := by
    have e := angleHJ h⁻¹ (H.inv_mem hh) u⁻¹ (J.inv_mem hu)
    rw [←mul_inv_rev,inverse_len,inverse_len,inverse_len] at e
    omega
  let R := 2*B+C+1
  let ball := MullerSchupp.Treewidth.finiteBall m 1 R
  let test (h:G) (B:Nat) := ∀u∈J,∀v∈J, m.norm.len u+m.norm.len (h*v*h⁻¹)≤m.norm.len (u*(h*v*h⁻¹))+B
  have short (h) (_ : h∈ball) (out:h∉J) : ∃b,test h b := by
    let _ := malnormal h out
    obtain ⟨b,cap⟩ := angle m C hyp J (J.map (MulAut.conj h).toMonoidHom) qj (conjugate_subgroup m C hyp J qj h)
    exact ⟨b,fun u hu v hv => cap u hu _ ⟨v,hv,rfl⟩⟩
  obtain ⟨K,all⟩ := finite_max ball (fun h => h∉J) test short (by
    intro x b c bc test u hu v hv
    have z := test u hu v hv
    omega)
  refine ⟨max (2*B+C) (K+4*R),?_⟩
  intro h hh out u hu v hv
  by_cases little : m.norm.len h≤R
  · have hb : h∈ball := MullerSchupp.Treewidth.contains_ball m 1 h R (by rw [←dist_one] at little; exact little)
    have a := all h hb out u hu v hv
    have p := mult_len m h⁻¹ (h*v*h⁻¹)
    have q := mult_len m (h⁻¹*(h*v*h⁻¹)) h
    have p' : h⁻¹*(h*v*h⁻¹)*h=v := by group
    rw [p'] at q
    rw [inverse_len] at p
    have z := mult_len m (u*h*v) h⁻¹
    rw [inverse_len] at z
    have zz : u*(h*v*h⁻¹)=u*h*v*h⁻¹ := by group
    rw [zz] at a
    omega
  · have a := angleJH u h hu hh
    have b := angleHJ h hh v hv
    have t := hyp u⁻¹ h 1 (h*v)
    change m.norm.len ((u⁻¹)⁻¹*h)+m.norm.len ((1:G)⁻¹*(h*v))≤
      max (m.norm.len ((u⁻¹)⁻¹*1)+m.norm.len (h⁻¹*(h*v)))
          (m.norm.len ((u⁻¹)⁻¹*(h*v))+m.norm.len ((1:G)⁻¹*h))+C at t
    simp only [inv_inv,inv_one,one_mul,mul_one,inv_mul_cancel_left] at t
    rw [←mul_assoc] at t
    dsimp [R] at little
    omega

#print axioms double_junction
end WellNestedWordProblem.Geometry.Quasiconvex
