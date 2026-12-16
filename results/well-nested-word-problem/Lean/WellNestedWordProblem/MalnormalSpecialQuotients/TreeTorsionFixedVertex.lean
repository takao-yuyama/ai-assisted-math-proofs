import WellNestedWordProblem.MalnormalSpecialQuotients.EllipticSplitting
import Mathlib.Tactic.Linarith

/-! Finite subgroups fix vertices in actions on simplicial trees
without inversions. A squared-distance sum over a finite orbit has
a minimum on a single vertex or a single edge. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open SimpleGraph
open scoped BigOperators

variable {V : Type} {X : SimpleGraph V}

private noncomputable def energy (S : Finset V) (u : V) : ℕ :=
  ∑ x ∈ S, (X.dist x u)^2

private theorem strict_midpoint (tree : X.IsTree) (S : Finset V) (occupied : S.Nonempty)
    {u r v : V} (left : X.Adj u r) (right : X.Adj v r) (distinct : u ≠ v) :
    2 * energy (X := X) S r < energy (X := X) S u + energy (X := X) S v := by
  have point (x : V) : 2*(X.dist x r)^2 < (X.dist x u)^2+(X.dist x v)^2 := by
    rcases tree.dist_eq_dist_add_one_of_adj x left with up | down
    · rcases tree.dist_eq_dist_add_one_of_adj x right with up' | down'
      · rw [up,up']; nlinarith
      · rw [up,down']; nlinarith
    · rcases tree.dist_eq_dist_add_one_of_adj x right with up' | down'
      · rw [up',down]; nlinarith
      · exact (distinct (WNPlane.TreeAction.down_unique tree x r u v left.symm right.symm
          down.symm down'.symm)).elim
  unfold energy
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  obtain ⟨z,hz⟩ := occupied
  exact Finset.sum_lt_sum (fun x _ => (point x).le) ⟨z,hz,point z⟩

private theorem adjacent_minima (tree : X.IsTree) (S : Finset V) (occupied : S.Nonempty) {u v : V}
    (left : ∀ w, energy (X := X) S u ≤ energy (X := X) S w)
    (right : ∀ w, energy (X := X) S v ≤ energy (X := X) S w) (different : u ≠ v) : X.Adj u v := by
  by_contra no
  obtain ⟨p,path,short⟩ := tree.connected.exists_path_of_dist u v
  have positive : 0 < X.dist u v :=
    Nat.pos_of_ne_zero fun z => different ((tree.connected u v).dist_eq_zero_iff.mp z)
  have long : 1 < p.length := by
    have ne : X.dist u v ≠ 1 := fun eq => no (dist_eq_one_iff_adj.mp eq)
    omega
  let f (i : ℕ) := energy (X := X) S (p.getVert i)
  have growing (i : ℕ) : i+1 ≤ p.length → f i ≤ f (i+1) ∧ (0 < i → f i < f (i+1)) := by
    induction i with
    | zero =>
        intro _
        exact ⟨by simpa only [f,Walk.getVert_zero] using left (p.getVert 1),fun impossible => (by omega : False).elim⟩
    | succ i ih =>
        intro valid
        have before := p.adj_getVert_succ (i := i) (by omega)
        have after := p.adj_getVert_succ (i := i+1) (by omega)
        have apart : p.getVert i ≠ p.getVert (i+2) := fun eq =>
          (by omega : i ≠ i+2) (path.getVert_injOn (by change i ≤ p.length; omega) (by exact valid) eq)
        have middle := strict_midpoint tree S occupied before after.symm apart
        change 2*f (i+1) < f i + f (i+2) at middle
        have previous := (ih (by omega)).1
        have step : f (i+1) < f (i+2) := by omega
        exact ⟨step.le,fun _ => step⟩
  have decline := (growing (p.length-1) (by omega)).2 (by omega)
  have ending : p.length-1+1 = p.length := by omega
  change energy (X := X) S (p.getVert (p.length-1)) <
    energy (X := X) S (p.getVert (p.length-1+1)) at decline
  rw [ending,Walk.getVert_length] at decline
  exact (not_lt_of_ge (right _)) decline

variable {G : Type} [Group G] [MulAction G V]

private theorem distance_of_move (tree : X.IsTree)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (g : G) (u v : V) :
    X.dist (g • u) (g • v) = X.dist u v := by
  have bound (h : G) (a b : V) : X.dist (h • a) (h • b) ≤ X.dist a b := by
    let f : X →g X := ⟨(h • ·),fun e => moves h e⟩
    obtain ⟨p,_,length⟩ := tree.connected.exists_path_of_dist a b
    have read := X.dist_le (p.map f)
    change X.dist (h • a) (h • b) ≤ (p.map f).length at read
    simpa only [Walk.length_map,length] using read
  exact le_antisymm (bound g u v) (by simpa only [inv_smul_smul] using bound g⁻¹ (g • u) (g • v))

theorem finite_subgroup_fixes_tree_vertex (tree : X.IsTree) (base : V)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (safe : WithoutInversions G X)
    (H : Subgroup G) [Finite H] : ∃ v : V, ∀ h : H, h.val • v = v := by
  classical
  let O := Set.range (fun h : H => h.val • base)
  let finite : O.Finite := Set.finite_range _
  let S := finite.toFinset
  have read (x : V) : x ∈ S ↔ ∃ h : H, h.val • base = x := finite.mem_toFinset
  have occupied : S.Nonempty := ⟨base,(read _).mpr ⟨1,one_smul G base⟩⟩
  have orbit_image (h : H) : S.image (h.val • ·) = S := by
    ext x
    constructor
    · rintro mem
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp mem
      obtain ⟨k,rfl⟩ := (read _).mp hy
      exact (read _).mpr ⟨h*k,mul_smul h.val k.val base⟩
    · intro mem
      obtain ⟨k,rfl⟩ := (read _).mp mem
      exact Finset.mem_image.mpr ⟨(h⁻¹*k : H).val • base,(read _).mpr ⟨h⁻¹*k,rfl⟩,by
        change h.val • ((h.val⁻¹*k.val) • base) = k.val • base
        rw [mul_smul,smul_inv_smul]⟩
  have invariant (h : H) (u : V) : energy (X := X) S (h.val • u) = energy (X := X) S u := by
    conv => lhs; rw [←orbit_image h]
    unfold energy
    have inj : Set.InjOn (fun x : V => h.val • x) (S : Set V) :=
      fun x _ y _ eq => (MulAction.toPerm h.val).injective eq
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl (fun x _ => congrArg (· ^ 2) (distance_of_move tree moves h.val x u))
  obtain ⟨n,⟨v,level⟩,least⟩ := Nat.findX (p := fun n => ∃ v, energy (X := X) S v = n) ⟨_,base,rfl⟩
  have min (w : V) : energy (X := X) S v ≤ energy (X := X) S w := by
    rw [level]
    by_contra! smaller
    exact least _ smaller ⟨w,rfl⟩
  refine ⟨v,fun h => ?_⟩
  by_contra no
  have eq := invariant h v
  have min' (w : V) : energy (X := X) S (h.val • v) ≤ energy (X := X) S w := eq.trans_le (min w)
  have adjacent := adjacent_minima tree S occupied min min' (Ne.symm no)
  apply safe h.val adjacent rfl
  by_contra not_swap
  have next := moves h.val adjacent
  have key := strict_midpoint tree S occupied adjacent next.symm (Ne.symm not_swap)
  rw [invariant h (h.val • v),eq] at key
  omega

theorem torsion_fixes_tree_vertex (tree : X.IsTree) (base : V)
    (moves : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v)) (safe : WithoutInversions G X)
    (g : G) (torsion : IsOfFinOrder g) : ∃ v : V, g • v = v := by
  let H := Subgroup.zpowers g
  let _ : Finite H := torsion.finite_zpowers
  obtain ⟨v,fixes⟩ := finite_subgroup_fixes_tree_vertex tree base moves safe H
  exact ⟨v,fixes ⟨g,Subgroup.mem_zpowers g⟩⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_subgroup_fixes_tree_vertex
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.torsion_fixes_tree_vertex
