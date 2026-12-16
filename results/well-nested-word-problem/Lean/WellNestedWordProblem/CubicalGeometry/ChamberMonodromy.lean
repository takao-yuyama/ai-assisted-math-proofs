import WellNestedWordProblem.CubicalGeometry.SquareOrbit
import Mathlib.GroupTheory.FiniteIndexNormalSubgroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-! Equivariant sheet identifications on all edges, satisfying the
square relations, give an actual finite permutation representation.
Its restriction at a fixed vertex is conjugate to the specified
local action. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths
variable {G A V:Type} [Group G] [Group A] [MulAction G V]
variable (B:Graded V) (o:V) (uniqueRoot:∀x,B.level x=0 → x=o)
variable (move:∀g:G,∀{x y},B.edge x y → B.edge (g•x) (g•y))

structure ChamberSheets (B:Graded V) (G A:Type) [Group G] [Group A] [MulAction G V] where
  edge : V→V→A
  closed : Closed B edge
  act : G→V→A
  identity : ∀x,act 1 x=1
  product : ∀g h x,act (g*h) x=act g (h•x)*act h x
  natural : ∀(g:G) {x y},B.edge x y → edge (g•x) (g•y)*act g y=act g x*edge x y

variable (D:ChamberSheets B G A)

private noncomputable def front (g:G) (x:V):A:=
  potential B D.edge (g•x)*D.act g x*(potential B D.edge x)⁻¹

include uniqueRoot move in
private theorem independent (g:G) (x:V):front B D g x=front B D g o:=by
  have step {u v:V} (e:B.edge u v):front B D g v=front B D g u:=by
    unfold front
    rw [←integrate B D.edge D.closed (move g e),←integrate B D.edge D.closed e,mul_inv_rev]
    calc
      potential B D.edge (g•u)*D.edge (g•u) (g•v)*D.act g v*((D.edge u v)⁻¹*(potential B D.edge u)⁻¹)
          = potential B D.edge (g•u)*(D.edge (g•u) (g•v)*D.act g v)*(D.edge u v)⁻¹*(potential B D.edge u)⁻¹ := by group
      _ = _ := by rw [D.natural g e]; group
  have h (n:ℕ):∀v,B.level v=n → front B D g v=front B D g o:=by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro v hv
      by_cases z:B.level v=0
      · rw [uniqueRoot v z]
      · obtain ⟨a,av,lower⟩:=B.down v z
        exact (step av).trans (ih _ (by omega) a rfl)
  exact h _ x rfl

include uniqueRoot move in
theorem sheet_representation :
    ∃ρ:G→*A,∀g x,ρ g=potential B D.edge (g•x)*D.act g x*(potential B D.edge x)⁻¹:=by
  let ρ:G→*A:={
    toFun:=fun g=>front B D g o
    map_one':=by simp [front,D.identity]
    map_mul' g h:=by
      change front B D (g*h) o=front B D g o*front B D h o
      rw [←independent B o uniqueRoot move D g (h•o)]
      simp only [front,mul_smul,D.product]
      group }
  exact ⟨ρ,fun g x=>(independent B o uniqueRoot move D g x).symm⟩

include uniqueRoot move in
theorem finite_sheet_kernel [Finite A]
    (detect:∀g:G,g≠1 → IsOfFinOrder g →
      ∃x:V,potential B D.edge (g•x)*D.act g x≠potential B D.edge x) :
    ∃N:FiniteIndexNormalSubgroup G,∀g∈N,IsOfFinOrder g→g=1:=by
  obtain ⟨ρ,eq⟩:=sheet_representation B o uniqueRoot move D
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ρ.ker,?_⟩
  intro g killed tor
  by_contra ne
  obtain ⟨x,fail⟩:=detect g ne tor
  have val:ρ g=1:=killed
  rw [eq g x] at val
  exact fail (mul_inv_eq_one.mp val)

#print axioms sheet_representation
#print axioms finite_sheet_kernel
end WellNestedWordProblem.CubicalGeometry.SquarePaths
