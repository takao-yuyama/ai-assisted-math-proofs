import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantPreimageBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalOrbits
import WNGeometryBottleneck

/-! A free cocompact action can read each carrier point as a
group element. The reading is equivariant, is exact on the
base orbit, and moves a bounded amount across a carrier edge. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.Geometry
open scoped Classical
noncomputable section

variable {A X : Type} [Group A] [MulAction A X]

structure CarrierOrbitCoordinates (d : Distance A) (D : Distance X) (o : X) where
  read : X→A
  equivariant : ∀ a x,read (a • x)=a*read x
  onBaseOrbit : ∀ a,read (a • o)=a
  offset : ℕ
  close : ∀ x,D.d x (read x • o)≤offset
  stepBound : ℕ
  edge : ∀ x y,D.d x y≤1 → d.d (read x) (read y)≤stepBound

theorem carrier_orbit_coordinates_exist [Finite (Orbit A X)] (d : Distance A) (D : Distance X) (o : X)
    (free : ∀ (a : A) (x : X),a • x=x → a=1)
    (moves : ∀ (g : A) (x y : X),D.d (g • x) (g • y)=D.d x y)
    (left : ∀ g x y : A,d.d (g*x) (g*y)=d.d x y)
    (proper : ∀ r,{g : A | D.d o (g • o)≤r}.Finite) : Nonempty (CarrierOrbitCoordinates d D o) := by
  classical
  let _ : Fintype (Orbit A X) := Fintype.ofFinite _
  let representative (q : Orbit A X) : X := if q=point A o then o else q.out
  have representative_orbit (q : Orbit A X) : point A (representative q)=q := by
    unfold representative
    split
    · exact (by assumption : q=point A o).symm
    · exact Quotient.out_eq q
  have atO : representative (point A o)=o := ite_eq_left rfl
  have same {g h : A} {x : X} (eq : g • x=h • x) : g=h := by
    have fixed : (g⁻¹*h) • x=x := by rw [mul_smul,←eq,inv_smul_smul]
    exact inv_mul_eq_one.mp (free _ _ fixed)
  have represents (x : X) : ∃ g : A,g • representative (point A x)=x :=
    Quotient.exact (representative_orbit (point A x)).symm
  choose read atX using represents
  have equivariant (g : A) (x : X) : read (g • x)=g*read x := by
    have data_ := atX (g • x)
    rw [orbit_move] at data_
    apply same
    rw [data_,mul_smul,atX]
  have reads (g : A) : read (g • o)=g := by
    have data_ := atX (g • o)
    rw [orbit_move,atO] at data_
    exact same data_
  let offset := Finset.univ.sup (fun q : Orbit A X=>D.d (representative q) o)
  have close (x : X) : D.d x (read x • o)≤offset := by
    nth_rw 1 [←atX x]
    rw [moves]
    exact Finset.le_sup (f:=fun q : Orbit A X=>D.d (representative q) o) (Finset.mem_univ _)
  let short := (proper (2*offset+1)).toFinset
  let bound := short.sup (d.d 1)
  refine ⟨⟨read,equivariant,reads,offset,close,bound,?_⟩⟩
  intro x y edge
  let a := read x
  let b := read y
  have pX := close x
  have pY := close y
  have t₁ := D.triangle (a • o) x (b • o)
  have t₂ := D.triangle x y (b • o)
  rw [D.symm (a • o) x] at t₁
  have upper : D.d (a • o) (b • o)≤2*offset+1 := by
    change D.d x (a • o)≤offset at pX
    change D.d y (b • o)≤offset at pY
    omega
  have pull := moves a⁻¹ (a • o) (b • o)
  rw [inv_smul_smul,←mul_smul] at pull
  have inShort : a⁻¹*b∈short := by
    apply (Set.Finite.mem_toFinset (proper (2*offset+1))).mpr
    change D.d o ((a⁻¹*b) • o)≤2*offset+1
    rwa [pull]
  have estimate := Finset.le_sup (f:=d.d 1) inShort
  have exactD := left a⁻¹ a b
  rw [inv_mul_cancel] at exactD
  exact exactD ▸ estimate

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.carrier_orbit_coordinates_exist
