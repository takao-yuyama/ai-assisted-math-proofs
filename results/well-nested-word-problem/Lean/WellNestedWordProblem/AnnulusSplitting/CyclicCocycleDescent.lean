import WellNestedWordProblem.AnnulusSplitting.PatternPotential
import WNGraphCutCocycleDescent

/-! Integer cocycles on the cyclic-subgroup cover have only one
possible period. If the cocycle is zero along a connected infinite
side of a finite cut, that period must vanish. -/

namespace WellNestedWordProblem.AnnulusSplitting

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WNExternal.OpenAI.Polyhedron.Voltage (rightAct)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCyclicCocycleDescent {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

omit [Fintype V] in
def identityGraphToCoset : liftedGraph v (1 : G) →g liftedGraph v a where
  toFun x := (x.1,identityCosetToCoset a x.2)
  map_rel' e := ⟨e.1,(identityCosetToCoset_equivariant a _ _).symm.trans
    (congrArg (identityCosetToCoset a) e.2)⟩

omit [Fintype V] in
theorem identityGraphToCoset_surjective : Function.Surjective (identityGraphToCoset v a) := by
  rintro ⟨i,s⟩
  obtain ⟨t,ht⟩ := identityCosetToCoset_onto a s
  exact ⟨(i,t),Prod.ext rfl ht⟩

omit [Fintype V] in
theorem identityGraphToCoset_lift {x : V × Geometry.Schreier.Vertex (1 : G)}
    {y : V × Geometry.Schreier.Vertex a} (e : (liftedGraph v a).Adj (identityGraphToCoset v a x) y) :
    ∃ z, (liftedGraph v (1 : G)).Adj x z ∧ identityGraphToCoset v a z = y :=
  ⟨(y.1,rightAct (v.value x.1 y.1) x.2),⟨e.1,rfl⟩,
    Prod.ext rfl ((identityCosetToCoset_equivariant a _ _).trans e.2)⟩

variable {v a}

omit [Fintype V] in
def translateIdentity (g : G) : Geometry.Schreier.Vertex (1 : G) → Geometry.Schreier.Vertex (1 : G) :=
  Quotient.lift (fun s => Geometry.Schreier.vertex 1 (g*s)) (fun _ _ same =>
    congrArg (fun s => Geometry.Schreier.vertex 1 (g*s)) (identityCoset_injective (Quotient.sound same)))

omit [Fintype V] in
def translateVertex (g : G) (x : V × Geometry.Schreier.Vertex (1 : G)) :
    V × Geometry.Schreier.Vertex (1 : G) := (x.1,translateIdentity g x.2)

omit [Fintype V] [DecidableEq V] in
theorem translateVertex_one (x : V × Geometry.Schreier.Vertex (1 : G)) :
    translateVertex 1 x = x := by
  obtain ⟨i,s⟩ := x
  induction s using Quotient.inductionOn with
  | _ s => exact Prod.ext rfl (congrArg (Geometry.Schreier.vertex 1) (one_mul s))

omit [Fintype V] [DecidableEq V] in
theorem translateVertex_mul (g h : G) (x : V × Geometry.Schreier.Vertex (1 : G)) :
    translateVertex (g*h) x = translateVertex g (translateVertex h x) := by
  obtain ⟨i,s⟩ := x
  induction s using Quotient.inductionOn with
  | _ s => exact Prod.ext rfl (congrArg (Geometry.Schreier.vertex 1) (mul_assoc g h s))

omit [Fintype V] in
theorem translateIdentity_rightAct (g k : G) (s : Geometry.Schreier.Vertex (1 : G)) :
    translateIdentity g (rightAct k s) = rightAct k (translateIdentity g s) := by
  induction s using Quotient.inductionOn with
  | _ s => exact congrArg (Geometry.Schreier.vertex 1) (mul_assoc g s k).symm

private theorem same_zpow (g : G) (k : ℤ) : (letI := Geometry.Electric.Combing.toGroup G; g ^ k) = g ^ k :=
  congrArg (fun S : Group G => letI := S; g ^ k)
    (show Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) from Group.ext rfl)

omit [Fintype V] in
theorem translateVertex_adj (g : G) {x y : V × Geometry.Schreier.Vertex (1 : G)}
    (e : (liftedGraph v (1 : G)).Adj x y) :
    (liftedGraph v (1 : G)).Adj (translateVertex g x) (translateVertex g y) := by
  refine ⟨e.1,?_⟩
  change rightAct (v.value x.1 y.1) (translateIdentity g x.2) = translateIdentity g y.2
  rw [← translateIdentity_rightAct,show rightAct (v.value x.1 y.1) x.2 = y.2 from e.2]

omit [Fintype V] in
theorem identityCosetToCoset_translate_zpow (a : G) (k : ℤ) (s : Geometry.Schreier.Vertex (1 : G)) :
    identityCosetToCoset a (translateIdentity (a ^ k) s) = identityCosetToCoset a s := by
  induction s using Quotient.inductionOn with
  | _ s =>
    change Geometry.Schreier.vertex a (a ^ k * s) = Geometry.Schreier.vertex a s
    exact ((Geometry.Schreier.same_coset a s _).mpr ⟨k,by rw [same_zpow]⟩).symm

omit [Fintype V] in
theorem project_translate (k : ℤ) (x : V × Geometry.Schreier.Vertex (1 : G)) :
    identityGraphToCoset v a (translateVertex (a ^ k) x) = identityGraphToCoset v a x :=
  Prod.ext rfl (identityCosetToCoset_translate_zpow a k x.2)

omit [Fintype V] in
theorem same_fiber_translate {x y : V × Geometry.Schreier.Vertex (1 : G)}
    (same : identityGraphToCoset v a x = identityGraphToCoset v a y) :
    ∃ k : ℤ, y = translateVertex (a ^ k) x := by
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  have eq : i = j := congrArg Prod.fst same
  subst j
  induction s using Quotient.inductionOn with
  | _ s =>
    induction t using Quotient.inductionOn with
    | _ t =>
      obtain ⟨k,hk⟩ := (Geometry.Schreier.same_coset a s t).mp (congrArg Prod.snd same)
      exact ⟨k,Prod.ext rfl (congrArg (Geometry.Schreier.vertex 1) (by simpa only [same_zpow] using hk))⟩

/-- A cocycle vanishing along an infinite connected side of a finite cut
in a cyclic quotient has an integral potential on that quotient. -/
theorem exists_potential_of_zero_on_connected_cut_side
    [SimplyConnectedSpace (CosetCover v (1 : G))]
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (side : ((liftedGraph v a).induce S).Preconnected)
    (c : v.IntegralCocycle (Geometry.Schreier.Vertex a))
    (vanishes : ∀ {x y}, (liftedGraph v a).Adj x y → x ∈ S → y ∈ S → c.value x y = 0) :
    ∃ H : V × Geometry.Schreier.Vertex a → ℤ, ∀ {x y}, (liftedGraph v a).Adj x y →
      c.value x y = H y - H x := by
  classical
  let D := liftedGraph v (1 : G)
  let π := identityGraphToCoset v a
  have onto := identityGraphToCoset_surjective v a
  let f : v.IntegralCocycle (Geometry.Schreier.Vertex (1 : G)) :=
    { value := fun x y => c.value (π x) (π y)
      triangle := by
        intro i j k face t
        change c.value (i,identityCosetToCoset a t) (j,identityCosetToCoset a (rightAct _ t)) +
          c.value (j,identityCosetToCoset a (rightAct _ t))
            (k,identityCosetToCoset a (rightAct _ t)) =
          c.value (i,identityCosetToCoset a t) (k,identityCosetToCoset a (rightAct _ t))
        simp only [identityCosetToCoset_equivariant]
        exact c.triangle face (identityCosetToCoset a t) }
  obtain ⟨b,hb⟩ := cut.leftInfinite.nonempty
  obtain ⟨u,_⟩ := onto b
  obtain ⟨h,along⟩ := exists_potential_of_zero_periods (D := D) connected u f.value
    (fun p => f.walkIntegral_loop p)
  have shift_diff (k : ℤ) {x y : V × Geometry.Schreier.Vertex (1 : G)} (p : D.Walk x y) :
      h (translateVertex (a ^ k) y) - h y = h (translateVertex (a ^ k) x) - h x := by
    induction p with
    | nil => rfl
    | cons e _ ih =>
      have before := along e
      have after := along (translateVertex_adj (a ^ k) e)
      simp only [f,π,project_translate] at after before
      omega
  have delta (k : ℤ) (x : V × Geometry.Schreier.Vertex (1 : G)) :
      h (translateVertex (a ^ k) x) - h x = h (translateVertex (a ^ k) u) - h u :=
    shift_diff k (connected u x).some
  let period : ℤ →+ ℤ :=
    { toFun := fun k => h (translateVertex (a ^ k) u) - h u
      map_zero' := by rw [zpow_zero,translateVertex_one,sub_self]
      map_add' k l := by
        rw [zpow_add,translateVertex_mul]
        have first := delta k (translateVertex (a ^ l) u)
        omega }
  have linear (k : ℤ) : period k = k * period 1 := by
    simpa only [Int.zsmul_eq_mul,mul_one] using map_zsmul period k (1 : ℤ)
  have variation (k : ℤ) (x : V × Geometry.Schreier.Vertex (1 : G)) :
      h (translateVertex (a ^ k) x) - h x = k * period 1 := (delta k x).trans (linear k)
  by_cases zero : period 1 = 0
  · have same_height {x y : V × Geometry.Schreier.Vertex (1 : G)} (eq : π x = π y) : h x = h y := by
      obtain ⟨k,rfl⟩ := same_fiber_translate eq
      have diff := variation k x
      rw [zero,mul_zero] at diff
      omega
    let H (x : V × Geometry.Schreier.Vertex a) := h ((onto x).choose)
    have pullback (x : V × Geometry.Schreier.Vertex (1 : G)) : H (π x) = h x :=
      same_height ((onto (π x)).choose_spec)
    refine ⟨H,fun {x y} e => ?_⟩
    let x' := (onto x).choose
    have hx : π x' = x := (onto x).choose_spec
    obtain ⟨y',edge,hy⟩ := identityGraphToCoset_lift (v := v) (a := a) (hx.symm ▸ e)
    have equality := along edge
    change c.value (π x') (π y') = h y' - h x' at equality
    rw [← pullback x',← pullback y',hx,hy] at equality
    exact equality
  · have separated {x y : V × Geometry.Schreier.Vertex (1 : G)} (image : π x = π y) (same : h x = h y) :
        x = y := by
      obtain ⟨k,rfl⟩ := same_fiber_translate image
      have diff := variation k x
      rw [← same,sub_self] at diff
      have kzero := (mul_eq_zero.mp diff.symm).resolve_right zero
      rw [kzero,zpow_zero,translateVertex_one]
    let _ := graphLocallyFinite v (1 : G)
    exact (cut.not_fiber_separated_by_constant_on_side connected oneEnd π onto
      (fun e => identityGraphToCoset_lift v a e) side h
      (fun e hx hy => by
        have he := along e
        change c.value (π _) (π _) = _ at he
        rw [vanishes (π.map_adj e) hx hy] at he
        omega)
      separated).elim

end WellNestedWordProblem.AnnulusSplitting
