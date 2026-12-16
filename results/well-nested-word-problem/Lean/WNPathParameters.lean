import WNPathPolynomialFamilies
import Mathlib.GroupTheory.Schreier

/-! Independent parameters take values in finitely generated groups and
enter only through their coordinate homomorphisms. Finite products permit
each child path to recover its coefficients independently. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathEquations
variable {G H D J K I : Type} [Group G]

theorem pullback (X : J→H→G) (Y : I→D→G) (f : D→H)
    (coordinates : ∀ j,(fun d => X j (f d))∈algebra Y) {v : H→G} (hv : v∈algebra X) :
    (fun d => v (f d))∈algebra Y := by
  obtain ⟨p,eq⟩ := (mem_iff_expression X v).mp hv
  have h := eval_mem Y coordinates p
  simpa only [eq] using h

structure Block (G : Type) [Group G] where
  carrier : Type
  [law : Group carrier]
  [fg : Group.FG carrier]
  coord : Type
  [finiteCoord : Finite coord]
  proj : coord→carrier→*G

attribute [instance] Block.law Block.fg Block.finiteCoord

structure Bundle (G : Type) [Group G] where
  vars : Type
  [finiteVars : Finite vars]
  block : vars→Block G

attribute [instance] Bundle.finiteVars

namespace Bundle
abbrev Points (b : Bundle G) := (v : b.vars)→(b.block v).carrier
abbrev Labels (b : Bundle G) := (v : b.vars) × (b.block v).coord
def coord (b : Bundle G) (j : b.Labels) (x : b.Points) := (b.block j.1).proj j.2 (x j.1)
def origin (b : Bundle G) : b.Points := fun _ => 1

def merge {A : Type} [Finite A] (b : A→Bundle G) : Bundle G where
  vars := (a : A) × (b a).vars
  block v := (b v.1).block v.2

def part {A : Type} [Finite A] (b : A→Bundle G) (x : (merge b).Points) (i : A) : (b i).Points :=
  fun j => x ⟨i,j⟩

def put {A : Type} [Finite A] (b : A→Bundle G) (x : ∀i,(b i).Points) : (merge b).Points :=
  fun ⟨i,j⟩ => x i j

@[simp] theorem part_put {A : Type} [Finite A] (b : A→Bundle G) (x : ∀i,(b i).Points) (i) :
    part b (put b x) i=x i := rfl

@[simp] theorem part_origin {A : Type} [Finite A] (b : A→Bundle G) (i) :
    part b (merge b).origin i=(b i).origin := rfl

theorem part_poly {A : Type} [Finite A] (b : A→Bundle G) (i : A) {v : (b i).Points→G}
    (h : v∈algebra (b i).coord) : (fun x => v (part b x i))∈algebra (merge b).coord := by
  apply pullback _ _ _ _ h
  intro j
  exact variable_mem (merge b).coord ⟨⟨i,j.1⟩,j.2⟩

def single (b : Block G) : Bundle G where
  vars := Unit
  block _ := b

def empty (G : Type) [Group G] : Bundle G where
  vars := Empty
  block := Empty.elim

end Bundle

structure Family (G K : Type) [Group G] where
  params : Bundle G
  value : params.Points→K→G
  polynomial (k : K) : (fun h => value h k)∈algebra params.coord

namespace Family
def constant (x : K→G) : Family G K where
  params := Bundle.empty G
  value _ := x
  polynomial k := Families.constant _ (x k)

def variablePool (F : Family G K) := Set.range F.params.block

theorem expressions (F : Family G K) (k : K) :
    ∃ p : Expr G F.params.Labels,∀ h,F.value h k=p.eval (fun j => F.params.coord j h) :=
  (mem_iff_expression _ _).mp (F.polynomial k)

end Family

def blockOfLoop [Finite I] (D : Subgroup (I→G×G)) (J : Subgroup D) [Group.FG J] : Block G where
  carrier := J
  coord := I×Bool
  proj j := (if j.2 then MonoidHom.fst G G else MonoidHom.snd G G).comp
    ((Pi.evalMonoidHom (fun _ : I => G×G) j.1).comp (D.subtype.comp J.subtype))

#print axioms Bundle.part_poly
#print axioms Family.expressions
end WellNestedWordProblem.PathCoefficients.Families
