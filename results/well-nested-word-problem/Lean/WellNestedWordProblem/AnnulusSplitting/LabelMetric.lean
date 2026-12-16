import WellNestedWordProblem.AnnulusSplitting.FrontierPowers
import WellNestedWordProblem.AnnulusSplitting.CornerCompactness

/-! Comparisons between lifted graph walks and the ambient word metric
on the labels of their vertices. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusLabelMetric {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "D" => liftedGraph v (1 : G)
local notation "O" => Geometry.wordDistance m

omit [Fintype V] [DecidableEq V] in
private theorem label_translation (g : G) (x y : Vertex) :
    (O).d (translateVertex g x).2.out (translateVertex g y).2.out = (O).d x.2.out y.2.out := by
  rw [translated_vertex_out, translated_vertex_out]
  exact MullerSchupp.CenterGeometry.dist_translate m.norm g x.2.out y.2.out

omit [DecidableEq V] in
/-- Only finitely many lifted vertices have labels in a bounded word ball. -/
theorem finite_label_ball (R : ℕ) : {x : Vertex | (O).d 1 x.2.out ≤ R}.Finite := by
  classical
  let B := (MullerSchupp.Treewidth.finiteBall m 1 R).toFinset
  apply (Set.finite_univ.prod B.finite_toSet).of_injOn (f := fun x : Vertex => (x.1, x.2.out))
  · intro x hx
    exact ⟨mem_univ _, List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ R hx)⟩
  · intro x _ y _ same
    change (x.1, x.2.out) = (y.1, y.2.out) at same
    have base : x.1 = y.1 := congrArg (Prod.fst : V × G → V) same
    have label : x.2.out = y.2.out := congrArg (Prod.snd : V × G → G) same
    exact Prod.ext base (Quotient.out_injective label)

/-- For a fixed label distance, any two such close vertices can be joined
by a lifted walk whose labels stay a uniformly bounded distance from the
first label. The bound is independent of the starting sheet. -/
theorem exists_bounded_label_walk (connected : (D).Preconnected) (R : ℕ) :
    ∃ N : ℕ, ∀ {x y : Vertex}, (O).d x.2.out y.2.out ≤ R →
      ∃ w : (D).Walk x y, ∀ z ∈ w.support, (O).d x.2.out z.2.out ≤ N := by
  classical
  let F := {x : Vertex | (O).d 1 x.2.out ≤ R}
  let _ : Fintype F := (finite_label_ball (V := V) m R).fintype
  let chooseWalk (s : F × F) : (D).Walk s.1.val s.2.val := (connected _ _).some
  let radius (s : F × F) := (chooseWalk s).support.toFinset.sup (fun z => (O).d 1 z.2.out)
  refine ⟨Finset.univ.sup radius, fun {x y} close => ?_⟩
  let g := x.2.out
  let u := translateVertex g⁻¹ x
  let w := translateVertex g⁻¹ y
  have origin : u.2.out = 1 := (translated_vertex_out g⁻¹ x).trans (inv_mul_cancel g)
  have both : (O).d u.2.out w.2.out ≤ R := (label_translation m g⁻¹ x y).le.trans close
  let s : F × F := (⟨u, by change (O).d 1 u.2.out ≤ R; rw [origin, (O).refl]; exact Nat.zero_le _⟩,
    ⟨w, by change (O).d 1 w.2.out ≤ R; simpa only [origin] using both⟩)
  let move : D →g D := ⟨translateVertex g, fun h => translateVertex_adj g h⟩
  have undo (z : Vertex) : move (translateVertex g⁻¹ z) = z := by
    change translateVertex g (translateVertex g⁻¹ z) = z
    rw [← translateVertex_mul, mul_inv_cancel, translateVertex_one]
  refine ⟨((chooseWalk s).map move).copy (undo x) (undo y), fun z hz => ?_⟩
  rw [Walk.support_copy, Walk.support_map] at hz
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
  have near : (O).d 1 r.2.out ≤ radius s := Finset.le_sup (f := fun z => (O).d 1 z.2.out) (List.mem_toFinset.mpr hr)
  have eq : (O).d x.2.out (move r).2.out = (O).d 1 r.2.out := by
    have moved := label_translation m g u r
    change (O).d (move u).2.out (move r).2.out = (O).d u.2.out r.2.out at moved
    have start : move u = x := undo x
    rwa [start, origin] at moved
  exact eq.trans_le (near.trans (Finset.le_sup (Finset.mem_univ s)))

/-- The word distance between the labels of adjacent lifted vertices is
bounded uniformly by the lengths of the finitely many base edge values. -/
theorem exists_adjacent_label_bound : ∃ N : ℕ, ∀ {x y : Vertex}, (D).Adj x y → (O).d x.2.out y.2.out ≤ N := by
  let length (xy : V × V) := (O).d 1 (v.value xy.1 xy.2)
  refine ⟨Finset.univ.sup length, fun {x y} adj => ?_⟩
  have toSheet (z : Vertex) : Geometry.Schreier.vertex 1 z.2.out = z.2 := Quotient.out_eq z.2
  have eq : y.2.out = x.2.out * v.value x.1 y.1 := by
    apply identityCoset_injective
    let move := Geometry.Schreier.rightTranslate 1 (v.value x.1 y.1)
    calc
      Geometry.Schreier.vertex 1 y.2.out = y.2 := toSheet y
      _ = move x.2 := adj.2.symm
      _ = move (Geometry.Schreier.vertex 1 x.2.out) := congrArg move (toSheet x).symm
      _ = Geometry.Schreier.vertex 1 (x.2.out * v.value x.1 y.1) := rfl
  have dist : (O).d x.2.out y.2.out = length (x.1, y.1) := by
    rw [eq]
    have moved := MullerSchupp.CenterGeometry.dist_translate m.norm x.2.out 1 (v.value x.1 y.1)
    change (O).d (x.2.out * 1) (x.2.out * v.value x.1 y.1) = length (x.1, y.1) at moved
    rwa [mul_one] at moved
  exact dist.trans_le (Finset.le_sup (Finset.mem_univ (x.1, y.1)))

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_bounded_label_walk
