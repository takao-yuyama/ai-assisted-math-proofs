import WellNestedWordProblem.RelativeSurfaceMaps.HNNBassSerreTree
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeCyclicTreeData

/-! The HNN tree has a finite quotient and no terminal vertices. Its
edge stabilizers are the conjugates of the image of the attaching
subgroup. Base-group conjugacy classes are elliptic. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.HNNTree

open HNNExtension HNNExtension.NormalWord MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
open WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.Refinement
attribute [local instance] WNPlane.projectInstance

variable {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
local notation "H" => HNNExtension G A B φ
local notation "s" => (HNNExtension.t : H)
local notation "inc" => (HNNExtension.of : G →* H)

def exponent : H →* Multiplicative ℤ :=
  HNNExtension.lift 1 (Multiplicative.ofAdd 1) (by intro a; simp)

@[simp] theorem exponent_of (a : G) : exponent φ (inc a) = 1 := by simp [exponent]
@[simp] theorem exponent_stable : exponent φ s = Multiplicative.ofAdd 1 := by simp [exponent]

def position : Vertex φ → ℤ :=
  Quotient.lift (fun g => (exponent φ g).toAdd) (by
    intro x y same
    obtain ⟨a,key⟩ := QuotientGroup.leftRel_apply.mp same
    change inc a = x⁻¹ * y at key
    have eq : y = x * inc a := by rw [key,mul_inv_cancel_left]
    rw [eq, map_mul, exponent_of, mul_one])

@[simp] theorem position_vertex (g : H) : position φ (vertex φ g) = (exponent φ g).toAdd := rfl

theorem position_move (g : H) (v : Vertex φ) :
    position φ (g • v) = (exponent φ g).toAdd + position φ v := by
  induction v using Quotient.inductionOn with
  | _ x =>
    change (exponent φ (g * x)).toAdd = _
    rw [map_mul]
    rfl

theorem position_forward {v w : Vertex φ} (edge : Forward φ v w) :
    position φ w = position φ v + 1 := by
  obtain ⟨g,rfl,rfl⟩ := edge
  change (exponent φ (g * s)).toAdd = (exponent φ g).toAdd + 1
  rw [map_mul,exponent_stable]
  rfl

variable (d : NormalWord.TransversalPair G A B)
local notation "T" => tree φ d
local notation "α" => action φ d

theorem no_inversion : NoInversion α := by
  intro g v w edge first second
  have ne {x y : Vertex φ} (step : Forward φ x y) (reverse : Forward φ y x) : False := by
    have a := position_forward φ step
    have b := position_forward φ reverse
    omega
  rcases (adjacent_iff φ d).mp edge with fwd | bkwd
  · exact ne fwd (by simpa only [← action_act φ d,first,second] using forward_move φ g fwd)
  · exact ne bkwd (by simpa only [← action_act φ d,first,second] using forward_move φ g bkwd)

theorem leafless (v : Vertex φ) : ¬ Pruning.Terminal T v := by
  induction v using Quotient.inductionOn with
  | _ x =>
    intro terminal
    have fwd : Forward φ (vertex φ x) (vertex φ (x * s)) := ⟨x,rfl,rfl⟩
    have bkwd : Forward φ (vertex φ (x * s⁻¹)) (vertex φ x) := ⟨_,rfl,by rw [inv_mul_cancel_right]⟩
    have equal := terminal _ _ ((adjacent_iff φ d).mpr (.inl fwd)) ((adjacent_iff φ d).mpr (.inr bkwd))
    have a := position_forward φ fwd
    have b := position_forward φ bkwd
    have eq := congrArg (position φ) equal
    omega

theorem no_global_fixed : ¬ ∃ v, ∀ g : H, (α).act g v = v := by
  rintro ⟨v,h⟩
  have e := position_move φ s v
  have same : s • v = v := h s
  rw [same,exponent_stable] at e
  change position φ v = (1 : ℤ) + position φ v at e
  omega

theorem finite_vertices : FiniteOrbits α := by
  refine ⟨[vertex φ 1],?_⟩
  intro v
  induction v using Quotient.inductionOn with
  | _ x =>
    exact ⟨vertex φ 1,by simp,x,by change vertex φ (x * 1) = vertex φ x; rw [mul_one]⟩

def baseEdge : Edge T :=
  ⟨vertex φ 1,vertex φ s,(adjacent_iff φ d).mpr (.inl (forward_base φ))⟩

theorem edge_translate (e : Edge T) :
    ∃ g : H, (α).onEdge g (baseEdge φ d) = e ∨ ((α).onEdge g (baseEdge φ d)).rev = e := by
  rcases e with ⟨x,y,adj⟩
  rcases (adjacent_iff φ d).mp adj with ⟨g,rfl,rfl⟩ | ⟨g,rfl,rfl⟩
  · exact ⟨g,Or.inl (Edge.ext (congrArg (vertex φ) (mul_one g)) rfl)⟩
  · exact ⟨g,Or.inr (Edge.ext rfl (congrArg (vertex φ) (mul_one g)))⟩

theorem finite_edges : FiniteEdgeOrbits α :=
  finite_edges_of_representatives α (fun _ : Unit => baseEdge φ d)
    (fun e => let ⟨g,h⟩ := edge_translate φ d e; ⟨(),g,h⟩)

theorem fixed_vertex {x : H} (g : H) :
    (α).act x (vertex φ g) = vertex φ g ↔ g⁻¹ * x * g ∈ Base φ := by
  change vertex φ (x * g) = vertex φ g ↔ _
  rw [eq_comm, vertex_eq, mul_assoc]

theorem elliptic_of_carried (x : H) (hit : ∃ g : H, g⁻¹ * x * g ∈ Base φ) :
    ∃ v, (α).act x v = v := by
  obtain ⟨g,h⟩ := hit
  exact ⟨vertex φ g,(fixed_vertex φ d g).mpr h⟩

private theorem conjugate_in_base (x : G) :
    s⁻¹ * inc x * s ∈ Base φ ↔ x ∈ B := by
  constructor
  · intro h
    by_contra outside
    let w : ReducedWord G A B := {
      head := 1
      toList := [(-1,x), (1,1)]
      chain := by simp [outside] }
    have eq : w.prod φ = s⁻¹ * inc x * s := by simp [w,ReducedWord.prod,mul_assoc]
    have impossible := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ w (by rwa [eq])
    simp [w] at impossible
  · intro hx
    let b : B := ⟨x,hx⟩
    exact ⟨φ.symm b,HNNExtension.equiv_symm_eq_conj (φ := φ) b⟩

theorem base_rim :
    Rim (a := α) (baseEdge φ d) = ((inc).comp B.subtype).range := by
  ext x
  change ((α).act x (vertex φ 1) = vertex φ 1 ∧ (α).act x (vertex φ s) = vertex φ s) ↔ _
  rw [fixed_vertex φ d, fixed_vertex φ d]
  simp only [inv_one,one_mul,mul_one]
  constructor
  · rintro ⟨⟨g,rfl⟩, edge⟩
    exact ⟨⟨g,(conjugate_in_base φ g).mp edge⟩,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨⟨b,rfl⟩,(conjugate_in_base φ b).mpr b.property⟩

theorem edge_groups (cyclic : Nonempty (Multiplicative ℤ ≃* B)) (e : Edge T) :
    Nonempty (Multiplicative ℤ ≃* Rim (a := α) e) := by
  obtain ⟨cyclic⟩ := cyclic
  let seed := baseEdge φ d
  let f : B →* H := (inc).comp B.subtype
  have inj : Function.Injective f := (HNNExtension.of_injective (φ := φ)).comp Subtype.val_injective
  let C : Rim (a := α) seed ≃* f.range := MulEquiv.subgroupCongr (base_rim φ d)
  let chart := (cyclic.trans (MonoidHom.ofInjective inj)).trans C.symm
  exact cyclic_edges_of_representatives α (fun _ : Unit => seed)
    (fun e => let ⟨g,h⟩ := edge_translate φ d e; ⟨(),g,h⟩) (fun _ => ⟨chart⟩) e

end WellNestedWordProblem.RelativeSurfaceMaps.HNNTree

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.HNNTree.no_inversion
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.HNNTree.edge_groups
