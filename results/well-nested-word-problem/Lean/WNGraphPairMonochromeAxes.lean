import WNGraphPairFiniteCrossingEdges
import WNGraphPairDistinctEnds

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {E B:Type} [DecidableEq E] [DecidableEq B]

def AtInfinity (b:B→Bool) (g:FreeGroup B) (f:FreeGroup E→*FreeGroup B) (v:Bool):Prop:=
  ∃N,∀x:FreeGroup E,N≤FreeGroup.norm x → firstSide b (g*f x)=v

def PositiveEnd (b:B→Bool) (a:FreeGroup B) (v:Bool):Prop:=
  ∃N,∀n:ℕ,N≤n → firstSide b (a^n)=v

theorem end_unique {b:B→Bool} {a:FreeGroup B} {u v:Bool} (p:PositiveEnd b a u) (q:PositiveEnd b a v):u=v:=by
  obtain ⟨m,h⟩:=p
  obtain ⟨n,k⟩:=q
  exact (h (max m n) (le_max_left ..)).symm.trans (k _ (le_max_right ..))

theorem subgroup_end {b:B→Bool} {g:FreeGroup B} {f:FreeGroup E→*FreeGroup B} {v:Bool}
    (shade:AtInfinity b g f v) (inj:Injective f) {a:FreeGroup E} (ne:a≠1):
    PositiveEnd b (g*f a*g⁻¹) v:=by
  obtain ⟨n,shade⟩:=shade
  have non:f a≠1:=fun eq=>ne (inj (eq.trans f.map_one.symm))
  obtain ⟨m,follow⟩:=tracking b g (f a) g⁻¹ non
  refine ⟨max n m,fun j hj=>?_⟩
  rw [conj_pow]
  exact (follow j (by omega)).trans (by simpa using shade (a^j) ((show n≤j by omega).trans (power_length ne j)))

theorem one_sign (b:B→Bool) (a:B) (x:FreeGroup B):
    ∃s:Bool,firstSide b (letter (a,s)*x)=b a:=by
  by_cases h:x.toWord.head?=some (a,false)
  · refine ⟨false,?_⟩
    simp [firstSide,←mk_letter,FreeGroup.toWord_mk_mul_eq,h]
  · refine ⟨true,?_⟩
    simp [firstSide,←mk_letter,FreeGroup.toWord_mk_mul_eq,h]

/-- If every conjugate of one nontrivial element has the same
positive-end colour, the original basis partition is constant. -/
theorem color_of_conjugates (b:B→Bool) (a:FreeGroup B) (ne:a≠1) (v:Bool)
    (all:∀g:FreeGroup B,PositiveEnd b (g*a*g⁻¹) v):∀d:B,b d=v:=by
  have side (g:FreeGroup B):∃m,∀j:ℕ,m≤j → firstSide b (g*a^j)=v:=by
    obtain ⟨m,atEnd⟩:=all g
    obtain ⟨n,eq⟩:=tracking b g a g⁻¹ ne
    refine ⟨max m n,fun j hj=>?_⟩
    rw [←eq j (by omega),←conj_pow]
    exact atEnd j (by omega)
  intro d
  obtain ⟨m,h⟩:=side (letter (d,false))
  obtain ⟨n,k⟩:=side (letter (d,true))
  obtain ⟨s,read⟩:=one_sign b d (a^(max m n))
  cases s with
  | false=>exact read.symm.trans (h _ (le_max_left ..))
  | true=>exact read.symm.trans (k _ (le_max_right ..))

#print axioms subgroup_end
#print axioms color_of_conjugates
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
