import WellNestedWordProblem.AnnulusSplitting.CyclicPowerCover
import WNNormalPatternMarkedDescent

/-! Finite subsets of the regular cover embed into all sufficiently high
power covers. Control the neighbours as well to retain the induced graph. -/

namespace WellNestedWordProblem.Geometry.Schreier

open Set
attribute [local instance] WNPlane.projectInstance

variable {G : Type} [Group G]

/-- A finite set of group elements has distinct images modulo all
sufficiently large positive powers of an infinite-order element. -/
theorem vertex_power_injOn_eventually {a : G} (live : Function.Injective (fun j : ℤ => a^j))
    {F : Set G} (finite : F.Finite) :
    ∃ M : ℕ, ∀ n > M, Set.InjOn (vertex (a^n)) F := by
  let differences := (fun pair : G × G => pair.2 * pair.1⁻¹) '' (F ×ˢ F)
  let exponents := (fun j : ℤ => a^j) ⁻¹' differences
  have small : exponents.Finite := ((finite.prod finite).image _).preimage live.injOn
  obtain ⟨M,bound⟩ := (small.image Int.natAbs).bddAbove
  refine ⟨M,fun n large x hx y hy same => ?_⟩
  let b := a^n
  obtain ⟨k,relation⟩ := (same_coset b x y).mp same
  have convert : (letI := Electric.Combing.toGroup G; b^k) = b^k :=
    congrArg (fun S : Group G => letI := S; b^k)
      (show Electric.Combing.toGroup G = (inferInstance : Group G) from Group.ext rfl)
  rw [convert] at relation
  have move : y = a^((n : ℤ)*k) * x := by simpa only [zpow_mul,zpow_natCast,b] using relation
  have exponent : (n : ℤ)*k ∈ exponents := by
    refine ⟨(x,y),⟨hx,hy⟩,?_⟩
    change y*x⁻¹ = a^((n : ℤ)*k)
    rw [move,mul_assoc,mul_inv_cancel,mul_one]
  have le := bound ⟨(n : ℤ)*k,exponent,rfl⟩
  change ((n : ℤ)*k).natAbs ≤ M at le
  rw [Int.natAbs_mul,Int.natAbs_natCast] at le
  have zero : k = 0 := by
    by_contra nonzero
    have positive : 1 ≤ k.natAbs := Int.natAbs_pos.mpr nonzero
    have lower : n ≤ n*k.natAbs := by
      simpa only [mul_one] using Nat.mul_le_mul_left n positive
    exact large.not_ge (lower.trans le)
  rw [zero,mul_zero,zpow_zero,one_mul] at move
  exact move.symm

end WellNestedWordProblem.Geometry.Schreier

namespace WellNestedWordProblem.AnnulusSplitting

open Set SimpleGraph WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
attribute [local instance] WNPlane.projectInstance cosetAction

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)

theorem identityGraphToCoset_power_injOn_eventually (live : Function.Injective (fun j : ℤ => a^j))
    {S : Set (V × Geometry.Schreier.Vertex (1 : G))} (finite : S.Finite) :
    ∃ M : ℕ, ∀ n > M, Set.InjOn (identityGraphToCoset v (a^n)) S := by
  let rep (x : V × Geometry.Schreier.Vertex (1 : G)) : G := x.2.out
  obtain ⟨M,test⟩ := Geometry.Schreier.vertex_power_injOn_eventually live (finite.image rep)
  have out (x : V × Geometry.Schreier.Vertex (1 : G)) : Geometry.Schreier.vertex 1 (rep x) = x.2 := Quotient.out_eq x.2
  refine ⟨M,fun n large x hx y hy same => ?_⟩
  have first : x.1 = y.1 := congrArg (fun q : V × Geometry.Schreier.Vertex (a^n) => q.1) same
  have second : identityCosetToCoset (a^n) x.2 = identityCosetToCoset (a^n) y.2 :=
    congrArg (fun q : V × Geometry.Schreier.Vertex (a^n) => q.2) same
  rw [← out x,← out y] at second
  have eq : rep x = rep y := test n large ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ second
  exact Prod.ext first ((out x).symm.trans ((congrArg (Geometry.Schreier.vertex 1) eq).trans (out y)))

private def cellFamilyVertices {k : ℕ} (C : Set (LiftedCell v (Geometry.Schreier.Vertex (1 : G)) k)) :
    Set (V × Geometry.Schreier.Vertex (1 : G)) :=
  ⋃ c ∈ C, Set.range (fun i : c.base.val => (i.val,c.sheet i))

private theorem cellFamilyVertices_finite {k : ℕ} {C : Set (LiftedCell v (Geometry.Schreier.Vertex (1 : G)) k)}
    (finite : C.Finite) : (cellFamilyVertices v C).Finite :=
  finite.biUnion fun c _ => Set.finite_range (fun i : c.base.val => (i.val,c.sheet i))

private theorem mem_cellFamilyVertices {k : ℕ} {C : Set (LiftedCell v (Geometry.Schreier.Vertex (1 : G)) k)}
    {c : LiftedCell v (Geometry.Schreier.Vertex (1 : G)) k} (hc : c ∈ C) (i : c.base.val) :
    (i.val,c.sheet i) ∈ cellFamilyVertices v C :=
  mem_iUnion₂.mpr ⟨c,hc,i,rfl⟩

/-- The projection identifies no cells in a fixed finite family for
sufficiently large powers. -/
theorem identityCellToCoset_power_injOn_eventually (live : Function.Injective (fun j : ℤ => a^j))
    {k : ℕ} (nonempty : 0 < k) {C : Set (LiftedCell v (Geometry.Schreier.Vertex (1 : G)) k)}
    (finite : C.Finite) :
    ∃ M : ℕ, ∀ n > M, Set.InjOn
      (LiftedCell.mapSheet (identityCosetToCoset (a^n)) (identityCosetToCoset_equivariant (a^n))) C := by
  obtain ⟨M,injective⟩ := identityGraphToCoset_power_injOn_eventually v a live (cellFamilyVertices_finite v finite)
  refine ⟨M,fun n large c hc d hd same => ?_⟩
  have base : c.base = d.base := congrArg (fun e : LiftedCell v (Geometry.Schreier.Vertex (a^n)) k => e.base) same
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (c.base.property.2.symm ▸ nonempty)
  have hj : i ∈ d.base.val := by rw [← base]; exact hi
  let x := (i,c.sheet ⟨i,hi⟩)
  let y := (i,d.sheet ⟨i,hj⟩)
  let π := identityGraphToCoset v (a^n)
  have hx : x ∈ cellFamilyVertices v C := mem_cellFamilyVertices v hc ⟨i,hi⟩
  have hy : y ∈ cellFamilyVertices v C := mem_cellFamilyVertices v hd ⟨i,hj⟩
  let map := LiftedCell.mapSheet (v := v) (identityCosetToCoset (a^n)) (identityCosetToCoset_equivariant (a^n)) (k := k)
  change map c = map d at same
  have atX : (map c).HasVertex (π x) := ⟨hi,rfl⟩
  have atY : (map d).HasVertex (π y) := ⟨hj,rfl⟩
  have atD : (map d).HasVertex (π x) := same ▸ atX
  have eq : π x = π y := Prod.ext rfl (atD.sheet.symm.trans atY.sheet)
  exact LiftedCell.eq_of_base_and_sheet base hi hj (congrArg Prod.snd (injective n large hx hy eq))

/-- Projection also reflects incidence between any two finite families of
cells, once the vertices of both families project injectively. -/
theorem identityCellToCoset_power_incidence_iff_eventually (live : Function.Injective (fun j : ℤ => a^j))
    {k l : ℕ} {C : Set (LiftedCell v (Geometry.Schreier.Vertex (1 : G)) k)}
    {D : Set (LiftedCell v (Geometry.Schreier.Vertex (1 : G)) l)} (finiteC : C.Finite) (finiteD : D.Finite) :
    ∃ M : ℕ, ∀ n > M, ∀ e ∈ C, ∀ f ∈ D,
      let π := identityCosetToCoset (a^n)
      let action := identityCosetToCoset_equivariant (a^n)
      (e.mapSheet π action).Incidence (f.mapSheet π action) ↔ e.Incidence f := by
  have small := (cellFamilyVertices_finite v finiteC).union (cellFamilyVertices_finite v finiteD)
  obtain ⟨M,injective⟩ := identityGraphToCoset_power_injOn_eventually v a live small
  refine ⟨M,fun n large e he f hf => ?_⟩
  let q := identityCosetToCoset (a^n)
  let action := identityCosetToCoset_equivariant (a^n)
  change (e.mapSheet q action).Incidence (f.mapSheet q action) ↔ e.Incidence f
  refine ⟨?_,LiftedCell.mapSheet_incidence q action⟩
  intro incident
  refine ⟨incident.base_subset,fun i => ?_⟩
  let j : f.base.val := ⟨i.val,incident.base_subset i.property⟩
  let π := identityGraphToCoset v (a^n)
  have projected : π (i.val,f.sheet j) = π (i.val,e.sheet i) := Prod.ext rfl (incident.sheet_eq i)
  have same := injective n large (Or.inr (mem_cellFamilyVertices v hf j))
    (Or.inl (mem_cellFamilyVertices v he i)) projected
  exact congrArg Prod.snd same

variable [Fintype V]

/-- The image of a finite vertex set has exactly the adjacencies it
had in the regular cover once the power is sufficiently large. -/
theorem identityGraphToCoset_power_induced_eventually (live : Function.Injective (fun j : ℤ => a^j))
    {S : Set (V × Geometry.Schreier.Vertex (1 : G))} (finite : S.Finite) :
    ∃ M : ℕ, ∀ n > M, let π := identityGraphToCoset v (a^n)
      Set.InjOn π S ∧ ∀ x ∈ S, ∀ y ∈ S,
        (liftedGraph v (a^n)).Adj (π x) (π y) ↔ (liftedGraph v (1 : G)).Adj x y := by
  let D := liftedGraph v (1 : G)
  let _ := graphLocallyFinite v (1 : G)
  let neighbors := ⋃ x ∈ S, D.neighborSet x
  let larger := S ∪ neighbors
  have small : larger.Finite := finite.union (finite.biUnion fun x _ => Set.toFinite (D.neighborSet x))
  obtain ⟨M,index⟩ := identityGraphToCoset_power_injOn_eventually v a live small
  refine ⟨M,fun n large => ?_⟩
  let π := identityGraphToCoset v (a^n)
  have inj := index n large
  refine ⟨inj.mono (fun _ hx => Or.inl hx),fun x hx y hy => ⟨?_,π.map_adj⟩⟩
  intro edge
  obtain ⟨z,hz,eq⟩ := identityGraphToCoset_lift v (a^n) edge
  have zMem : z ∈ larger := Or.inr (mem_iUnion₂.mpr ⟨x,hx,hz⟩)
  have zy : z = y := inj zMem (Or.inl hy) eq
  exact zy ▸ hz

end WellNestedWordProblem.AnnulusSplitting

#print axioms WellNestedWordProblem.Geometry.Schreier.vertex_power_injOn_eventually
#print axioms WellNestedWordProblem.AnnulusSplitting.identityCellToCoset_power_injOn_eventually
#print axioms WellNestedWordProblem.AnnulusSplitting.identityCellToCoset_power_incidence_iff_eventually
#print axioms WellNestedWordProblem.AnnulusSplitting.identityGraphToCoset_power_induced_eventually
