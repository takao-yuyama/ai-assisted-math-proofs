import WellNestedWordProblem.CubicalGeometry.ElectricPaths

/-! The relative metric on every induced peripheral subgroup is proper.
Each geodesic between the endpoints of an admissible length-n detour is
covered by n+1 sets of uniformly bounded diameter. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup

private theorem bound_arc {V A : Type} {D : Distance V} (a : Arc D) (s : List A) (M : Nat)
    (part : A → V → Prop) (cover : ∀ i ≤ a.n, ∃ t ∈ s, part t (a.v i))
    (diam : ∀ t ∈ s, ∀ x y, part t x → part t y → D.d x y ≤ M) :
    a.n < s.length*(M+1) := by
  classical
  by_contra! long
  let p := M+1
  have location (i : Fin (s.length+1)) : i.val*p ≤ a.n :=
    (Nat.mul_le_mul_right p (by omega : i.val ≤ s.length)).trans long
  choose color inside sits using fun i : Fin (s.length+1) => cover (i.val*p) (location i)
  let f (i : Fin (s.length+1)) : s.toFinset := ⟨color i,List.mem_toFinset.mpr (inside i)⟩
  have apart (i j : Fin (s.length+1)) (before_ : i.val < j.val) : f i ≠ f j := by
    intro eq
    have same : color i = color j := congrArg Subtype.val eq
    have close := diam (color i) (inside i) _ _ (sits i) (same ▸ sits j)
    rw [a.iso _ _ (Nat.mul_le_mul_right p before_.le) (location j)] at close
    have gap := Nat.mul_le_mul_right p (show i.val+1 ≤ j.val from before_)
    rw [Nat.succ_mul] at gap
    dsimp [p] at *
    omega
  have inject : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with lt|same|gt
    · exact (apart i j lt eq).elim
    · exact Fin.ext same
    · exact (apart j i gt eq.symm).elim
  have small := Fintype.card_le_of_injective f inject
  have cap := List.toFinset_card_le s
  simp only [Fintype.card_fin,Fintype.card_coe] at small
  omega

variable {G T I : Type} [GroupLaw G] {ev : T → G} [Fintype I]

theorem detour_bound (m : Marking ev) (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (P : I → Subgroup G) (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i)
    (n : Nat) : ∃ B : Nat, ∀ (u : Coset P) (x y : G), x ∈ carrier P u → y ∈ carrier P u →
      ElectricDetour m P u x y n → (wordDistance m).d x y ≤ B := by
  classical
  let R := Q+1+2*C*n
  obtain ⟨B,cross⟩ := bounded_neighborhoods m P am R
  let M := max B (2*R)
  refine ⟨(n+1)*(M+1),?_⟩
  intro u x y hx hy path
  obtain ⟨s,len,away,track⟩ := track_detour m C Q hyp P qc u path
  obtain ⟨a,a0,a1,an⟩ := OrdinaryHyperbolicity.geodesic m x y
  let part (t : G ⊕ Coset P) (v : G) := Near m P u v R ∧ ∃ z ∈ region P t, (wordDistance m).d v z ≤ R
  have cover (i : Nat) (hi : i ≤ a.n) : ∃ t ∈ s, part t (a.v i) := by
    obtain ⟨z,⟨t,ht,mem⟩,dist⟩ := track a a0 a1 i hi
    obtain ⟨w,hw,close⟩ := convex_coset m P Q qc u a (a0 ▸ hx) (a1 ▸ hy) i hi
    exact ⟨t,ht,⟨w,hw,by dsimp [R]; omega⟩,z,mem,dist⟩
  have diam (t) (ht : t ∈ s) (p q) (hp : part t p) (hq : part t q) : (wordDistance m).d p q ≤ M := by
    obtain ⟨pu,z,hz,pz⟩ := hp
    obtain ⟨qu,w,hw,qw⟩ := hq
    cases t with
    | inl v =>
      have e : z=v := hz
      have f : w=v := hw
      have close := (wordDistance m).triangle p v q
      rw [(wordDistance m).symm v q] at close
      rw [e] at pz; rw [f] at qw
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      omega
    | inr v =>
      have ne : u ≠ v := fun eq => away (eq ▸ ht)
      exact (cross u v ne p q pu ⟨z,hz,pz⟩ qu ⟨w,hw,qw⟩).trans (Nat.le_max_left _ _)
  have cap := bound_arc a s M part cover diam
  rw [an,len] at cap
  exact cap.le

/-- Finite forbidden-coset balls give the proper relative metric. The
bound holds for all translates and for all paths of at most n edges. -/
theorem relative_balls (m : Marking ev) (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (P : I → Subgroup G) (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i)
    (u : Coset P) (x : G) (hx : x ∈ carrier P u) (n : Nat) :
    {y : G | y ∈ carrier P u ∧ ∃ k ≤ n, ElectricDetour m P u x y k}.Finite := by
  classical
  choose B cap using detour_bound m C Q hyp P qc am
  let M := (Finset.range (n+1)).sup B
  apply (MullerSchupp.Treewidth.finiteBall m x M).finite_toSet.subset
  rintro y ⟨hy,k,le,walk⟩
  exact MullerSchupp.Treewidth.contains_ball m x y M ((cap k u x y hx hy walk).trans
    (Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega))))

#print axioms detour_bound
#print axioms relative_balls
end WellNestedWordProblem.CubicalGeometry.Depth
