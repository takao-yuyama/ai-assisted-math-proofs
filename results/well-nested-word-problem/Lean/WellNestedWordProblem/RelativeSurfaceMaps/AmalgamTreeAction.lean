import WellNestedWordProblem.RelativeSurfaceMaps.AmalgamBassSerreTree
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeCyclicTreeData

/-! For a two-factor amalgam with proper attaching maps, the
subdivided tree has a finite quotient, is leafless, and has edge
stabilizers conjugate to the amalgamating subgroup. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree

open Monoid PushoutI MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
open WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.Refinement
attribute [local instance] WNPlane.projectInstance

variable {C : Type} [Group C] {F : Bool → Type} [∀ i, Group (F i)]
variable (φ : ∀ i, C →* F i)
variable [∀ i, DecidableEq (F i)] (d : NormalWord.Transversal φ)
local notation "H" => PushoutI φ
local notation "T" => tree φ d
local notation "α" => action φ d

theorem no_inversion : NoInversion α := by
  intro g v w adjacent moves
  have edge := (adjacent_iff φ d).mp adjacent
  rcases v with m | ⟨i,v⟩ <;> rcases w with n | ⟨j,w⟩
  · exact edge.elim
  · cases moves
  · cases moves
  · exact edge.elim

omit [(i : Bool) → DecidableEq (F i)] in
private theorem outside_image (i : Bool) (proper : ¬ Function.Surjective (φ i)) :
    ∃ x : F i, x ∉ (φ i).range := by
  classical
  by_contra! h
  exact proper (fun x => h x)

omit [(i : Bool) → DecidableEq (F i)] in
include d in
private theorem outside_base (i : Bool) {x : F i} (outside : x ∉ (φ i).range) :
    PushoutI.of (φ := φ) i x ∉ (PushoutI.base φ).range := by
  rintro ⟨c,eq⟩
  exact outside ⟨c,PushoutI.of_injective d.injective i ((PushoutI.of_apply_eq_base φ i c).trans eq)⟩

omit [(i : Bool) → DecidableEq (F i)] in
include d in
private theorem outside_factor (i j : Bool) (different : i ≠ j) {x : F j} (outside : x ∉ (φ j).range) :
    PushoutI.of (φ := φ) j x ∉ (PushoutI.of (φ := φ) i).range := by
  intro h
  have both : PushoutI.of (φ := φ) j x ∈ (PushoutI.of (φ := φ) i).range ⊓ (PushoutI.of (φ := φ) j).range :=
    ⟨h,⟨x,rfl⟩⟩
  rw [PushoutI.inf_of_range_eq_base_range d.injective different] at both
  exact outside_base φ d j outside both

theorem leafless (proper : ∀ i, ¬ Function.Surjective (φ i)) (v : Vertex φ) :
    ¬ Pruning.Terminal T v := by
  rcases v with m | ⟨i,v⟩
  · intro terminal
    let x := atEndpoint φ false (target φ false m)
    let y := atEndpoint φ true (target φ true m)
    have eq := terminal x y ((adjacent_iff φ d).mpr rfl) ((adjacent_iff φ d).mpr rfl)
    have color := congrArg Sigma.fst (Sum.inr.inj eq)
    exact Bool.false_ne_true color
  · induction v using Quotient.inductionOn with
    | _ g =>
      intro terminal
      obtain ⟨x,outside⟩ := outside_image φ i (proper i)
      let a := atMiddle φ (middle φ g)
      let b := atMiddle φ (middle φ (g * PushoutI.of (φ := φ) i x))
      have eq : endpoint φ i g = endpoint φ i (g * PushoutI.of (φ := φ) i x) := by
        apply (endpoint_eq φ i).mpr
        rw [inv_mul_cancel_left]
        exact ⟨x,rfl⟩
      have eb : (T).Adj (atEndpoint φ i (endpoint φ i g)) b :=
        (adjacent_iff φ d).mpr eq.symm
      have same := (middle_eq φ).mp (Sum.inl.inj (terminal a b ((adjacent_iff φ d).mpr rfl) eb))
      change g⁻¹ * (g * PushoutI.of (φ := φ) i x) ∈ (PushoutI.base φ).range at same
      rw [inv_mul_cancel_left] at same
      exact outside_base φ d i outside same

theorem fixed_middle {x : H} (g : H) :
    (α).act x (atMiddle φ (middle φ g)) = atMiddle φ (middle φ g) ↔
      g⁻¹ * x * g ∈ (PushoutI.base φ).range := by
  change Sum.inl (middle φ (x * g)) = Sum.inl (middle φ g) ↔ _
  rw [Sum.inl.injEq,eq_comm,middle_eq,mul_assoc]

theorem fixed_endpoint {x : H} (i : Bool) (g : H) :
    (α).act x (atEndpoint φ i (endpoint φ i g)) = atEndpoint φ i (endpoint φ i g) ↔
      g⁻¹ * x * g ∈ (PushoutI.of (φ := φ) i).range := by
  change Sum.inr (⟨i,endpoint φ i (x * g)⟩ : Σ j, Endpoint φ j) =
    Sum.inr (⟨i,endpoint φ i g⟩ : Σ j, Endpoint φ j) ↔ _
  rw [Sum.inr.injEq,Sigma.mk.injEq,heq_iff_eq,eq_self_iff_true,true_and,eq_comm,endpoint_eq,mul_assoc]

theorem no_global_fixed (proper : ∀ i, ¬ Function.Surjective (φ i)) :
    ¬ ∃ v, ∀ g : H, (α).act g v = v := by
  rintro ⟨(m | ⟨i,v⟩),all⟩
  · obtain ⟨g,rfl⟩ := Quotient.exists_rep m
    obtain ⟨x,outside⟩ := outside_image φ false (proper false)
    let y := PushoutI.of (φ := φ) false x
    have inside := (fixed_middle φ d g).mp (all (g * y * g⁻¹))
    rw [show g⁻¹ * (g * y * g⁻¹) * g = y by group] at inside
    exact outside_base φ d false outside inside
  · obtain ⟨g,rfl⟩ := Quotient.exists_rep v
    obtain ⟨x,outside⟩ := outside_image φ (!i) (proper (!i))
    let y := PushoutI.of (φ := φ) (!i) x
    have inside := (fixed_endpoint φ d i g).mp (all (g * y * g⁻¹))
    rw [show g⁻¹ * (g * y * g⁻¹) * g = y by group] at inside
    have diff : i ≠ !i := by cases i <;> decide
    exact outside_factor φ d i (!i) diff outside inside

theorem finite_vertices : FiniteOrbits α := by
  let m := atMiddle φ (middle φ 1)
  let v (i : Bool) := atEndpoint φ i (endpoint φ i 1)
  refine ⟨[m, v false, v true],?_⟩
  rintro (x | ⟨i,x⟩)
  · obtain ⟨g,rfl⟩ := Quotient.exists_rep x
    exact ⟨m,by simp,g,congrArg (fun x => atMiddle φ (middle φ x)) (mul_one g)⟩
  · obtain ⟨g,rfl⟩ := Quotient.exists_rep x
    exact ⟨v i,by cases i <;> simp,g,congrArg (fun x => atEndpoint φ i (endpoint φ i x)) (mul_one g)⟩

def baseEdge (i : Bool) : Edge T :=
  ⟨atMiddle φ (middle φ 1),atEndpoint φ i (endpoint φ i 1),(adjacent_iff φ d).mpr rfl⟩

theorem edge_translate (e : Edge T) :
    ∃ (i : Bool) (g : H), (α).onEdge g (baseEdge φ d i) = e ∨
      ((α).onEdge g (baseEdge φ d i)).rev = e := by
  rcases e with ⟨(m | ⟨i,v⟩),(n | ⟨j,w⟩),adj⟩
  · exact ((adjacent_iff φ d).mp adj).elim
  · have eq : target φ j m = w := (adjacent_iff φ d).mp adj
    subst w
    obtain ⟨g,rfl⟩ := Quotient.exists_rep m
    exact ⟨j,g,.inl (Edge.ext (congrArg (fun g => atMiddle φ (middle φ g)) (mul_one g))
      (congrArg (fun g => atEndpoint φ j (endpoint φ j g)) (mul_one g)))⟩
  · have eq : target φ i n = v := (adjacent_iff φ d).mp adj
    subst v
    obtain ⟨g,rfl⟩ := Quotient.exists_rep n
    exact ⟨i,g,.inr (Edge.ext (congrArg (fun g => atEndpoint φ i (endpoint φ i g)) (mul_one g))
      (congrArg (fun g => atMiddle φ (middle φ g)) (mul_one g)))⟩
  · exact ((adjacent_iff φ d).mp adj).elim

theorem finite_edges : FiniteEdgeOrbits α :=
  finite_edges_of_representatives α (baseEdge φ d) (edge_translate φ d)

theorem base_rim (i : Bool) : Rim (a := α) (baseEdge φ d i) = (PushoutI.base φ).range := by
  ext x
  change ((α).act x (atMiddle φ (middle φ 1)) = atMiddle φ (middle φ 1) ∧
    (α).act x (atEndpoint φ i (endpoint φ i 1)) = atEndpoint φ i (endpoint φ i 1)) ↔ _
  rw [fixed_middle φ d, fixed_endpoint φ d]
  simp only [inv_one,one_mul,mul_one]
  exact ⟨And.left,fun h => ⟨h,base_in_factor φ i h⟩⟩

theorem edge_groups (cyclic : Nonempty (Multiplicative ℤ ≃* C)) (e : Edge T) :
    Nonempty (Multiplicative ℤ ≃* Rim (a := α) e) := by
  obtain ⟨cyclic⟩ := cyclic
  apply cyclic_edges_of_representatives α (baseEdge φ d) (edge_translate φ d) _ e
  intro i
  exact ⟨cyclic.trans ((MonoidHom.ofInjective (PushoutI.base_injective d.injective)).trans
    (MulEquiv.subgroupCongr (base_rim φ d i).symm))⟩

theorem elliptic_of_carried (x : H) (hit : ∃ (g : H) (i : Bool),
    g⁻¹ * x * g ∈ (PushoutI.of (φ := φ) i).range) :
    ∃ v, (α).act x v = v := by
  obtain ⟨g,i,h⟩ := hit
  exact ⟨atEndpoint φ i (endpoint φ i g),(fixed_endpoint φ d i g).mpr h⟩

end WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree.no_global_fixed
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree.edge_groups
