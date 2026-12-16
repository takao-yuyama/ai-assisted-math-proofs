import WellNestedWordProblem.RelativeSurfaceMaps.HNNCosetNormalForms
import WellNestedWordProblem.RelativeSurfaceMaps.RootedFromLevels
import WNPlaneCyclic
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The HNN Bass–Serre tree, rooted at the base group. The normal
word of an inverse representative identifies the unique lower neighbor
of each nonroot vertex. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.HNNTree

open HNNExtension MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance

variable {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
local notation "H" => HNNExtension G A B φ
local notation "s" => (HNNExtension.t : H)

def Forward (v w : Vertex φ) : Prop :=
  ∃ g : H, v = vertex φ g ∧ w = vertex φ (g * s)

def Adj (v w : Vertex φ) : Prop := Forward φ v w ∨ Forward φ w v

theorem forward_base : Forward φ (vertex φ (1 : H)) (vertex φ s) :=
  ⟨1,rfl,by rw [one_mul]⟩

theorem forward_move (g : H) {v w : Vertex φ} (edge : Forward φ v w) :
    Forward φ (g • v) (g • w) := by
  obtain ⟨x,rfl,rfl⟩ := edge
  exact ⟨g * x,rfl,congrArg (vertex φ) (mul_assoc g x s).symm⟩

theorem adj_move (g : H) {v w : Vertex φ} (edge : Adj φ v w) : Adj φ (g • v) (g • w) :=
  edge.imp (forward_move φ g) (forward_move φ g)

private theorem mk_mul_base (x : H) (a : G) : vertex φ x = vertex φ (x * HNNExtension.of a) := by
  apply (vertex_eq φ).mpr
  rw [inv_mul_cancel_left]
  exact ⟨a,rfl⟩

private theorem attach_factor {x y : H} (eq : vertex φ x = vertex φ y) :
    ∃ a : G, y = x * HNNExtension.of a := by
  obtain ⟨a,read⟩ := (vertex_eq φ).mp eq
  exact ⟨a,by rw [read,mul_inv_cancel_left]⟩

theorem adjacent_step (x : H) {w : Vertex φ} (adj : Adj φ (vertex φ x) w) :
    ∃ (a : G) (u : ℤˣ), w = vertex φ (x * HNNExtension.of a * (s ^ (u : ℤ))) := by
  rcases adj with ⟨g,start,finish⟩ | ⟨g,finish,start⟩
  · obtain ⟨a,split⟩ := attach_factor φ start
    exact ⟨a,1,by simpa [← split] using finish⟩
  · obtain ⟨a,split⟩ := attach_factor φ start
    refine ⟨a,-1,?_⟩
    rw [← split]
    simpa using finish

theorem step_adjacent (x : H) (a : G) (u : ℤˣ) :
    Adj φ (vertex φ x) (vertex φ (x * HNNExtension.of a * (s ^ (u : ℤ)))) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl ⟨x * HNNExtension.of a,mk_mul_base φ x a,by simp⟩
  · refine Or.inr ⟨x * HNNExtension.of a * s⁻¹,by simp,?_⟩
    simpa using mk_mul_base φ x a

variable (d : NormalWord.TransversalPair G A B)

noncomputable def height (v : Vertex φ) : ℕ := (labels φ d v).length

private theorem step_height (v w : Vertex φ) (edge : Adj φ v w) :
    (labels φ d v ≠ [] ∧ labels φ d w = (labels φ d v).tail) ∨
    height φ d w = height φ d v + 1 := by
  revert edge
  induction v using Quotient.inductionOn with
  | _ x =>
    intro adj
    obtain ⟨a,u,rfl⟩ := adjacent_step φ x adj
    rcases coset_step φ d x a u with lower | ⟨b,h⟩
    · exact Or.inl lower
    · exact Or.inr ((congrArg List.length h).trans rfl)

private theorem length_tail_add {X : Type} {xs : List X} (h : xs ≠ []) :
    xs.tail.length + 1 = xs.length := by
  rcases List.exists_cons_of_ne_nil h with ⟨x,r,rfl⟩
  rfl

private theorem find_lower (v : Vertex φ) (nv : v ≠ vertex φ 1) :
    ∃ w, Adj φ v w ∧ labels φ d w = (labels φ d v).tail := by
  revert nv
  induction v using Quotient.inductionOn with
  | _ x =>
    intro nv
    have nonempty : labels φ d (vertex φ x) ≠ [] :=
      fun eq => nv (labels_injective φ d (eq.trans (labels_root φ d).symm))
    obtain ⟨a,u,read⟩ := lower_step φ d x nonempty
    exact ⟨_, step_adjacent φ x a u, read⟩

noncomputable def levels : Levels (Adj φ) where
  root := vertex φ 1
  height := height φ d
  root_zero := congrArg List.length (labels_root φ d)
  zero_root _v h := labels_injective φ d
    ((List.length_eq_zero_iff.mp h).trans (labels_root φ d).symm)
  symmetric {_v _w} edge := edge.symm
  step {v w} edge := by
    rcases step_height φ d v w edge with ⟨nonempty,read⟩ | h
    · exact Or.inl (by simpa [height,read] using length_tail_add nonempty)
    · exact Or.inr h.symm
  down v nv := by
    obtain ⟨w,edge,read⟩ := find_lower φ d v nv
    have nonempty : labels φ d v ≠ [] :=
      fun eq => nv (labels_injective φ d (eq.trans (labels_root φ d).symm))
    refine ⟨w, ⟨edge,?_⟩, ?_⟩
    · simpa [height,read] using length_tail_add nonempty
    · intro y hy
      rcases step_height φ d v y hy.1 with ⟨_,lower⟩ | higher
      · exact labels_injective φ d (lower.trans read.symm)
      · have sizes := hy.2
        omega

noncomputable abbrev tree := (levels φ d).rooted

theorem adjacent_iff {v w : Vertex φ} : (tree φ d).Adj v w ↔ Adj φ v w :=
  (levels φ d).adjacency

noncomputable def action : MullerSchupp.GroupTree.Action H (Vertex φ) (tree φ d) :=
  (levels φ d).action (fun g v => g • v) (one_smul H) (mul_smul : ∀ (g h : H) v, (g * h) • v = g • h • v)
    (adj_move φ)

@[simp] theorem action_act (g : H) (v : Vertex φ) : (action φ d).act g v = g • v := rfl

end WellNestedWordProblem.RelativeSurfaceMaps.HNNTree

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.HNNTree.adjacent_iff
