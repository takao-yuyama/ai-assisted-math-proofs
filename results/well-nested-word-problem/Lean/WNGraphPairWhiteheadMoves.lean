import WNGraphPairWhiteheadPorts
import Mathlib.GroupTheory.FreeGroup.Basic

namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E:Type} [DecidableEq E]

def letter : Direction E→FreeGroup E
  | (e,true) => FreeGroup.of e
  | (e,false) => (FreeGroup.of e)⁻¹

omit [DecidableEq E] in
@[simp] theorem opposite_letter (d:Direction E) : letter (opposite d)=(letter d)⁻¹ := by
  rcases d with ⟨e,b⟩; cases b <;> simp [letter,opposite]

def contribution (sector:Direction E→Bool) (p:FreeGroup E) (d:Direction E) : FreeGroup E :=
  if sector d then p else 1

/-- For a generator other than the multiplier, record independently
which of its two germs belong to the chosen side of the Whitehead cut. -/
def move (sector:Direction E→Bool) (a:Direction E) (p:FreeGroup E) : FreeGroup E→*FreeGroup E :=
  FreeGroup.lift (fun j=>if j=a.1 then FreeGroup.of j else
    contribution sector p (j,true)*FreeGroup.of j*(contribution sector p (j,false))⁻¹)

theorem fixed (sector:Direction E→Bool) (a:Direction E) (p:FreeGroup E) :
    move sector a p (letter a)=letter a := by
  rcases a with ⟨j,b⟩; cases b <;> simp [letter,move]

theorem moves (sector:Direction E→Bool) (a d:Direction E) (p:FreeGroup E) (outside:d.1≠a.1) :
    move sector a p (letter d)=contribution sector p d*letter d*(contribution sector p (opposite d))⁻¹ := by
  rcases d with ⟨j,b⟩; cases b <;> simp [letter,move,opposite,outside,mul_assoc]

private theorem cancel (sector:Direction E→Bool) (a:Direction E) (p:FreeGroup E)
    (hp:move sector a p p=p) :
    (move sector a p).comp (move sector a p⁻¹)=MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro j
  by_cases eq:j=a.1
  · simp [move,eq]
  · have fixed_factor (d:Direction E) :
        move sector a p (contribution sector p⁻¹ d)=(contribution sector p d)⁻¹ := by
      cases h:sector d <;> simp [contribution,h,hp]
    simp only [MonoidHom.comp_apply,MonoidHom.id_apply]
    rw [show move sector a p⁻¹ (FreeGroup.of j)=contribution sector p⁻¹ (j,true)*
      FreeGroup.of j*(contribution sector p⁻¹ (j,false))⁻¹ by simp [move,eq]]
    rw [map_mul,map_mul,map_inv,fixed_factor,fixed_factor]
    rw [show move sector a p (FreeGroup.of j)=contribution sector p (j,true)*
      FreeGroup.of j*(contribution sector p (j,false))⁻¹ by simp [move,eq]]
    group

def automorphism (sector:Direction E→Bool) (a:Direction E) : MulAut (FreeGroup E) where
  toFun := move sector a (letter a)
  invFun := move sector a (letter a)⁻¹
  left_inv x := by
    have f:=cancel sector a (letter a)⁻¹ (by rw [map_inv,fixed])
    rw [inv_inv] at f
    exact DFunLike.congr_fun f x
  right_inv x := DFunLike.congr_fun (cancel sector a (letter a) (fixed sector a _)) x
  map_mul' := map_mul _

/-- Deleting the multiplier letters from the middle of the substituted
word leaves exactly one possible inserted multiplier per change of
side at a turn. -/
def middle (a d:Direction E) : List (Direction E) := if d.1=a.1 then [] else [d]
def eval (w:List (Direction E)) : FreeGroup E := (w.map letter).prod

theorem factored (sector:Direction E→Bool) (a:Direction E) (yes:sector a=true) (no:sector (opposite a)=false)
    (d:Direction E) : automorphism sector a (letter d) =
      contribution sector (letter a) d*eval (middle a d)*(contribution sector (letter a) (opposite d))⁻¹ := by
  by_cases eq:d.1=a.1
  · rcases a with ⟨i,bi⟩; rcases d with ⟨j,bj⟩; change j=i at eq; subst j
    cases bi <;> cases bj <;> simp_all [automorphism,move,contribution,eval,middle,letter,opposite]
  · simpa [automorphism,eval,middle,eq] using moves sector a d (letter a) eq

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.factored
