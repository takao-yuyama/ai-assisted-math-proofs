import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitEdgesInCarriers
import WellNestedWordProblem.MalnormalSpecialQuotients.SameCoarseAuxiliaryCarriers

/-! A path in a quotient intersection has a first exit from the
image of a boundary neighbourhood. A lift of that single edge
locates a developed site just outside the neighbourhood. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

theorem reachable_crosses_vertex_set {V : Type} (X : SimpleGraph V) (A : Set V) {x y : V}
    (reachable : X.Reachable x y) (start : x∈A) (finish : y∉A) :
    ∃ u∈A, ∃ v∉A, X.Adj u v := by
  classical
  obtain ⟨p⟩ := reachable
  induction p with
  | nil => exact (finish start).elim
  | @cons a b c ab _ ih =>
    by_cases inside : b∈A
    · exact ih inside finish
    · exact ⟨a,start,b,inside,ab⟩

namespace ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section
variable {G L V : Type} [Group G] [Nonempty G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

omit [Nonempty G] in
theorem quotient_first_exit_in_two_carriers
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (A B₁ B₂ : Set (sites X o)) (R : ℕ) :
    let z := vertex (V := sites X o) G
    let Q := z '' B₁∩z '' B₂
    ∀ x y : Q, (((developedGraph X o).map z).induce Q).Reachable x y →
      x.val∈z '' A → y.val∉z '' Superconvex.neighborhood (metric X o) A R →
      ∃ p : sites X o, p∉Superconvex.neighborhood (metric X o) A R ∧
        p∈Superconvex.neighborhood (metric X o) A (R+1) ∧
        (∃ g : G, p∈g • B₁) ∧ (∃ g : G, p∈g • B₂) := by
  let z := vertex (V := sites X o) G
  let Q := z '' B₁∩z '' B₂
  let D := metric X o
  let U := z '' Superconvex.neighborhood D A R
  let Y := ((developedGraph X o).map z).induce Q
  change ∀ x y : Q, Y.Reachable x y → x.val∈z '' A → y.val∉U → _
  intro x y path start finish
  have inU : x.val∈U := by
    obtain ⟨u,hu,hz⟩ := start
    exact ⟨u,⟨u,hu,(D.refl _).le.trans (Nat.zero_le _)⟩,hz⟩
  obtain ⟨u,hu,v,hv,adj⟩ := reachable_crosses_vertex_set Y (Subtype.val ⁻¹' U) path inU finish
  obtain ⟨a,⟨b,hb,da⟩,read⟩ := hu
  obtain ⟨_,p,q,step,readP,readQ⟩ :=
    (SimpleGraph.map_adj' z (developedGraph X o) u.val v.val).mp adj
  obtain ⟨g,move⟩ := Quotient.exact (read.trans readP.symm)
  change g • p=a at move
  let w := g • q
  have outlet : z w=v.val := (vertex_smul g q).trans readQ
  have out : w∉Superconvex.neighborhood D A R := fun inside => hv ⟨w,inside,outlet⟩
  have near : D.d w a=1 := by
    change D.d (g • q) a=1
    rw [←move,iso,D.symm]
    exact step
  have carries (B : Set (sites X o)) (h : v.val∈z '' B) : ∃ g : G, w∈g • B := by
    obtain ⟨t,ht,readT⟩ := h
    obtain ⟨g,translate⟩ := Quotient.exact (outlet.trans readT.symm)
    exact ⟨g,t,ht,translate⟩
  exact ⟨w,out,⟨b,hb,(D.triangle w a b).trans (by omega)⟩,
    carries B₁ v.property.1,carries B₂ v.property.2⟩

end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.quotient_first_exit_in_two_carriers
