import WellNestedWordProblem.MalnormalSpecialQuotients.HybridPairedWallOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexOrbitStabilizer

/-! Stabilizer cosets index the translates of finitely many
cut seeds. Cocompact supports give local finiteness of the
whole translated wall family in a proper geodesic action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
noncomputable section

variable {G X I : Type} [Group G] [MulAction G X]
variable (K : I→Subgroup G)

abbrev CosetWall := Σ i : I,G ⧸ K i

@[instance_reducible] def cosetWallAction : MulAction G (CosetWall K) where
  smul g z := ⟨z.1,g • z.2⟩
  one_smul z := Sigma.ext rfl (heq_of_eq (one_smul G z.2))
  mul_smul g h z := Sigma.ext rfl (heq_of_eq (mul_smul g h z.2))

variable (side : I→X→Bool)
variable (stable : ∀ i (g : G),g∈K i → ∀ x,side i (g • x)=side i x)

def cosetWallSide (w : CosetWall K) (x : X) : Bool :=
  translatedWallSide (K w.1) (side w.1) (stable w.1) w.2 x

theorem coset_wall_side_equivariant (g : G) (w : CosetWall K) (x : X) :
    letI := cosetWallAction K
    cosetWallSide K side stable (g • w) (g • x)=cosetWallSide K side stable w x :=
  translated_wall_side_equivariant (K w.1) (side w.1) (stable w.1) g w.2 x

theorem coset_wall_stabilizer_at_base (i : I) :
    letI := cosetWallAction K
    MulAction.stabilizer G (⟨i,QuotientGroup.mk 1⟩ : CosetWall K)=K i := by
  let _ := cosetWallAction K
  ext h
  change (⟨i,(QuotientGroup.mk (h*1) : G⧸K i)⟩ : CosetWall K)=⟨i,QuotientGroup.mk 1⟩ ↔ h∈ K i
  rw [mul_one]
  constructor
  · intro eq
    have read : (QuotientGroup.mk h : G⧸K i)=QuotientGroup.mk 1 :=
      eq_of_heq (Sigma.ext_iff.mp eq).2
    have before := QuotientGroup.eq.mp read
    simpa only [mul_one,inv_inv] using (K i).inv_mem before
  · intro hh
    apply congrArg (Sigma.mk i)
    apply QuotientGroup.eq.mpr
    simpa only [mul_one] using (K i).inv_mem hh

theorem coset_walls_have_finitely_many_orbits [Finite I] :
    letI := cosetWallAction K
    HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (CosetWall K)) := by
  let _ := cosetWallAction K
  refine ⟨I,inferInstance,fun i=>⟨i,QuotientGroup.mk 1⟩,?_⟩
  ext w
  constructor
  · exact fun _=>Set.mem_univ _
  · intro _
    obtain ⟨i,q⟩ := w
    obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
    exact ⟨i,⟨g,Subgroup.mem_top _⟩,congrArg (Sigma.mk i) (congrArg QuotientGroup.mk (mul_one _))⟩

theorem coset_wall_separators_finite [Finite I]
    {D : Distance X} (geodesic : Geodesic D)
    (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ x : X,Finite (MulAction.stabilizer G x))
    (B : I→Set X) (banks : ∀ i,HasOrbitBank (K i) (B i))
    (cut : ∀ (i : I) (x y : X),D.d x y≤1 → x∉B i → y∉B i → side i x=side i y)
    (x y : X) : {w : CosetWall K | cosetWallSide K side stable w x≠cosetWallSide K side stable w y}.Finite := by
  let profile (w : CosetWall K) := translatedWallSupport (K w.1) (B w.1) (banks w.1) w.2
  have unit (x y : X) (near : D.d x y≤1) (w : CosetWall K) (hx : x∉profile w) (hy : y∉profile w) :
      cosetWallSide K side stable w x=cosetWallSide K side stable w y := by
    obtain ⟨i,q⟩ := w
    obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
    have out (z : X) (hz : z∉profile ⟨i,QuotientGroup.mk g⟩) : g⁻¹ • z∉B i :=
      fun mem=>hz ⟨g⁻¹ • z,mem,smul_inv_smul g z⟩
    exact cut i _ _ ((isometric g⁻¹ x y).trans_le near) (out x hx) (out y hy)
  obtain ⟨p,start,finish,_⟩ := geodesic x y
  let pool (i : Fin (p.n+1)) := {w : CosetWall K | p.v i.val∈profile w}
  have finite (i : Fin (p.n+1)) : (pool i).Finite :=
    finite_translated_supports_for_finite_wall_orbits proper K B banks _
  apply (Set.finite_iUnion finite).subset
  intro w sep
  by_contra out
  have outside (j : ℕ) (hj : j≤p.n) : p.v j∉profile w :=
    fun h=>out (Set.mem_iUnion.mpr ⟨⟨j,by omega⟩,h⟩)
  have eq (j : ℕ) (hj : j≤p.n) :
      cosetWallSide K side stable w (p.v 0)=cosetWallSide K side stable w (p.v j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have short : D.d (p.v j) (p.v (j+1))≤1 := by rw [p.iso j (j+1) (by omega) hj];omega
      exact (ih (by omega)).trans (unit _ _ short w (outside j (by omega)) (outside (j+1) hj))
  have final := eq p.n le_rfl
  change cosetWallSide K side stable w p.first=cosetWallSide K side stable w p.last at final
  rw [start,finish] at final
  exact sep final

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.coset_wall_separators_finite
