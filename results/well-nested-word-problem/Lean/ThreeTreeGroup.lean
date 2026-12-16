import ThreeTreeNonMCFL

/-! Identification with multiplication in an ordinary direct product.
The first factor may be any group containing the indicated two free generators. -/

namespace WellNestedWordProblem.ThreeTree
namespace Product
open WellNestedWordProblem.ThreeTree.Scanner WellNestedWordProblem.ThreeTree.Witness
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.FreeWordProblem (FreeOn Balanced)


variable {G : Type} [GroupLaw G]

def genValue (g : Bool→G) (a : Letter) : G×Int :=
  match a with
  | .a s => (MullerSchupp.FreeWordProblem.letter g (false,s),0)
  | .b s => (MullerSchupp.FreeWordProblem.letter g (true,s),0)
  | .t s => (GroupLaw.one, sign s)

def multiply (x y : G×Int) : G×Int := (GroupLaw.mul x.1 y.1,x.2+y.2)
def identity : G×Int := (GroupLaw.one,0)

def evaluate (g : Bool→G) : List Letter→G×Int
  | [] => identity
  | a::w => multiply (genValue g a) (evaluate g w)

theorem evaluate_parts (g : Bool→G) (w : List Letter) :
    evaluate g w = (MullerSchupp.GrammarDifferences.read (MullerSchupp.FreeWordProblem.letter g) (w.filterMap freeLetter), score center 0 w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [evaluate, ih]
    cases a with
    | a s =>
      apply Prod.ext
      · rfl
      · change 0+score center 0 w=0+score center (0+0) w
        simp
    | b s =>
      apply Prod.ext
      · rfl
      · exact congrArg (0+·) (center_independent 0 (0+sign s) w)
    | t s =>
      apply Prod.ext
      · exact GroupLaw.one_mul _
      · change sign s+score center 0 w=sign s+score center (0+0) w
        simp

theorem evaluate_append (g : Bool→G) (u v : List Letter) :
    evaluate g (u++v)=multiply (evaluate g u) (evaluate g v) := by
  induction u with
  | nil => simp [evaluate,identity,multiply]
  | cons t u ih =>
    simp only [List.cons_append,evaluate,ih,multiply]
    rw [GroupLaw.assoc,Int.add_assoc]

/-- Reading the six signed standard generators in the ordinary direct product
is exactly the free-projection/central-exponent criterion. -/
theorem identity_iff (g : Bool→G) (free : FreeOn g) (w : List Letter) :
    evaluate g w=identity ↔ Scanner.WordProblem w := by
  rw [evaluate_parts]
  change ((_,_)=(GroupLaw.one, (0 : Int))) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · intro ⟨a,b⟩; exact ⟨MullerSchupp.FreeWordProblem.balanced_of_unit g free _ a,b⟩
  · intro ⟨a,b⟩; exact ⟨MullerSchupp.FreeWordProblem.balanced_unit g a,b⟩

theorem no_linear_grammar (g : Bool→G) (free : FreeOn g) :
    ¬ HasLinear (fun w => evaluate g w=identity) := by
  have eq : (fun w => evaluate g w=identity) = Scanner.WordProblem :=
    funext (fun w => propext (identity_iff g free w))
  rw [eq]; exact not_multiple_context_free

theorem no_well_nested_grammar (k : Nat) (g : Bool→G) (free : FreeOn g) :
    ¬ WellNestedWordProblem.WellNestedInsertion.HasWellNested k (fun w => evaluate g w=identity) := by
  have eq : (fun w => evaluate g w=identity) = Scanner.WordProblem :=
    funext (fun w => propext (identity_iff g free w))
  rw [eq]; exact not_well_nested k

end Product
end WellNestedWordProblem.ThreeTree
