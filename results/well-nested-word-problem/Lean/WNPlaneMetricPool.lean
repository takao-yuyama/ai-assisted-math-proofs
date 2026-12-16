import WNPlaneOrientedCosets
import WNPlaneGeometricFrame
import WNGeometryElectric

/-! Select finitely many representative tests before any blue words are
specified. Each whole-piece test gives a uniform bound in the metric
obtained by electrifying a finite family of directions. -/
namespace WNPlane.OrientedCosets
open VirtualCentralizer WellNestedWordProblem.EndpointCover
open WellNestedWordProblem.Geometry
attribute [local instance] WNPlane.projectInstance
variable {G I X Y:Type} [Group G]

theorem select_pool [Finite I] {L:Type} {Val:I→Type} (lines:L→Set Y) (Q:(i:I)→Set (Val i)) (obs:(i:I)→Val i→Y) :
    ∃pool:Finset (Test L Y),∀i,(∃t:Test L Y,∀x∈Q i,t.holds lines (obs i x))→
      ∃t∈pool,∀x∈Q i,t.holds lines (obs i x) := by
  classical
  let _ := Fintype.ofFinite I
  let active := Finset.univ.filter (fun i => ∃t:Test L Y,∀x∈Q i,t.holds lines (obs i x))
  let pick (i:↥active) := Classical.choose (Finset.mem_filter.mp i.property).2
  refine ⟨Finset.univ.image pick,?_⟩
  intro i good
  let j : ↥active := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩⟩
  exact ⟨pick j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,Classical.choose_spec (Finset.mem_filter.mp j.property).2⟩

theorem selected_directions (A:Axes.System G) (pool:Finset (Test (Line A) G)) :
    ∃dirs:Finset A.Dir,∀D:Distance G,(∀c x y:G,D.d (c*x) (c*y)=D.d x y)→
    (∀d∈dirs,∃B:ℕ,∀g∈positive (A.axis d),D.d 1 g≤B)→
    ∃K:ℕ,∀t∈pool,∀g:G,t.holds Subtype.val g→D.d 1 g≤K := by
  classical
  choose base offset cite using fun l:Line A => l.property
  let ds (t:Test (Line A) G) : Finset A.Dir := match t with
    | .point _ => ∅
    | .line l => {base l}
  let dirs := pool.biUnion ds
  refine ⟨dirs,?_⟩
  intro D left diameter
  have bound (t:↥pool) : ∃K:ℕ,∀g:G,t.val.holds Subtype.val g→D.d 1 g≤K := by
    obtain ⟨t,ht⟩ := t
    cases t with
    | point a => exact ⟨D.d 1 a,fun g hg => (show g=a from hg) ▸ le_rfl⟩
    | line l =>
      have md:base l∈dirs := Finset.mem_biUnion.mpr ⟨_,ht,Finset.mem_singleton_self _⟩
      obtain ⟨B,near⟩ := diameter _ md
      refine ⟨D.d 1 (offset l)+B,?_⟩
      intro g hg
      change g∈l.val at hg
      rw [cite l] at hg
      have short := near _ hg
      have eq : D.d (offset l) g=D.d 1 ((offset l)⁻¹*g) := by simpa using (left (offset l) 1 ((offset l)⁻¹*g))
      exact (D.triangle 1 (offset l) g).trans (Nat.add_le_add_left (eq ▸ short) _)
  choose cap hcap using bound
  let K := Finset.univ.sup cap
  exact ⟨K,fun t ht g hg => (hcap ⟨t,ht⟩ g hg).trans (Finset.le_sup (f:=cap) (Finset.mem_univ _))⟩

theorem conjugate_bound (D:Distance G) (left:∀c x y:G,D.d (c*x) (c*y)=D.d x y)
    (c:G) (H:Subgroup G) (near:∀g∈H,D.d 1 (Axes.push c g)≤1) :
    ∃K:ℕ,∀g∈H,D.d 1 g≤K := by
  refine ⟨D.d 1 c⁻¹+1+D.d 1 c,?_⟩
  intro g hg
  let p := Axes.push c g
  have tr : D.d 1 (c⁻¹*p) ≤ D.d 1 c⁻¹ + 1 := by
    have eq : D.d c⁻¹ (c⁻¹*p)=D.d 1 p := by simpa using left c⁻¹ 1 p
    exact (D.triangle _ _ _).trans (Nat.add_le_add_left (eq ▸ near g hg) _)
  have eq : D.d (c⁻¹*p) g=D.d 1 c := by simpa [p,Axes.push,MulAut.conj_apply,mul_assoc] using left (c⁻¹*p) 1 c
  exact (D.triangle 1 (c⁻¹*p) g).trans (Nat.add_le_add tr (le_of_eq eq))

#print axioms selected_directions
end WNPlane.OrientedCosets
