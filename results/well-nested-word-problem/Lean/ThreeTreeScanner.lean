import ThreeTreeSwitches
import FreeWordProblem

/-! Integer heights and height-dependent signed coordinates on the standard
six-letter alphabet of F(a,b) × Z. -/

namespace WellNestedWordProblem.ThreeTree
namespace Scanner

inductive Letter where | a (negative : Bool) | b (negative : Bool) | t (negative : Bool)
  deriving DecidableEq, Repr

def letters : List Letter := [.a false,.a true,.b false,.b true,.t false,.t true]
theorem allLetters (x : Letter) : x∈letters := by cases x with
  | a s | b s | t s => cases s <;> decide

def sign (s : Bool) : Int := if s then -1 else 1
def shift : Letter→Int
  | .b s => sign s
  | _ => 0

def height (x : Int) : List Letter→Int
  | [] => x
  | t::w => height (x+shift t) w

def score (q : Int→Letter→Int) (x : Int) : List Letter→Int
  | [] => 0
  | t::w => q x t + score q (x+shift t) w

def counted (q : Int→Letter→Int) (x : Int) : List (Letter×Bool)→Int
  | [] => 0
  | (t,b)::w => (if b then q x t else 0) + counted q (x+shift t) w

def edge (i x : Int) : Letter→Int
  | .a s => if x=i then sign s else 0
  | _ => 0

def center (_ : Int) : Letter→Int
  | .t s => sign s
  | _ => 0

def isCentral : Letter→Nat
  | .t _ => 1
  | _ => 0

def kept (t : Letter) : Bool := match t with | .b _ => false | _ => true

def freeLetter : Letter → Option (MullerSchupp.FreeWordProblem.Signed Bool)
  | .a s => some (false,s)
  | .b s => some (true,s)
  | .t _ => none

/-- The standard free word criterion and the independent central exponent. -/
def WordProblem (w : List Letter) : Prop := MullerSchupp.FreeWordProblem.Balanced (w.filterMap freeLetter) ∧ score center 0 w=0

theorem height_add (x y : Int) (w : List Letter) : height (x+y) w=x+height y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons t w ih => simp only [height,Int.add_assoc]; exact ih x (y+shift t)

theorem height_from (x : Int) (w : List Letter) : height x w=x+height 0 w := by simpa using height_add x 0 w

theorem height_append (x : Int) (u v : List Letter) : height x (u++v) = height (height x u) v := by
  induction u generalizing x with | nil => rfl | cons a u ih => exact ih _

theorem score_append (q : Int→Letter→Int) (x : Int) (u v : List Letter) :
    score q x (u++v) = score q x u+score q (height x u) v := by
  induction u generalizing x with
  | nil => simp [score, height]
  | cons a u ih => simp [score, height, ih, Int.add_assoc]

theorem counted_append (q : Int→Letter→Int) (x : Int) (u v : List (Letter×Bool)) :
    counted q x (u++v) = counted q x u+counted q (height x (u.map Prod.fst)) v := by
  induction u generalizing x with
  | nil => simp [counted,height]
  | cons a u ih => obtain ⟨t,b⟩ := a; simp [counted, height, ih, Int.add_assoc]

def embedFree (a : MullerSchupp.FreeWordProblem.Signed Bool) : Letter := if a.1 then .b a.2 else .a a.2

theorem erase_t (i x : Int) (w : List Letter) :
    height x ((w.filterMap freeLetter).map embedFree) = height x w ∧
    score (edge i) x ((w.filterMap freeLetter).map embedFree) = score (edge i) x w := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    cases a with
    | a s => exact ⟨(ih _).1,congrArg (_ + ·) (ih _).2⟩
    | b s => exact ⟨(ih _).1,congrArg (_ + ·) (ih _).2⟩
    | t s =>
      change height x ((w.filterMap freeLetter).map embedFree) = height (x+0) w ∧
        score (edge i) x ((w.filterMap freeLetter).map embedFree) = 0+score (edge i) (x+0) w
      simpa using ih x

theorem balanced_scan {v : List (MullerSchupp.FreeWordProblem.Signed Bool)} (d : MullerSchupp.FreeWordProblem.Balanced v) (i x : Int) :
    height x (v.map embedFree)=x ∧ score (edge i) x (v.map embedFree)=0 := by
  induction d generalizing x with
  | empty => exact ⟨rfl,rfl⟩
  | join du dv iu iv =>
    rw [List.map_append, height_append, score_append, (iu x).1, (iu x).2, (iv x).1, (iv x).2]
    simp
  | wrap a mid ih =>
    obtain ⟨g,s⟩ := a
    cases g <;> cases s <;>
      simp [MullerSchupp.FreeWordProblem.flip, embedFree, score, shift, height, height_append, score_append, edge,
        sign, (ih _).1, (ih _).2] <;> grind

theorem wp_edge {w : List Letter} (ok : WordProblem w) (i x : Int) : score (edge i) x w=0 :=
  (erase_t i x w).2.symm.trans (balanced_scan ok.1 i x).2

theorem center_independent (x y : Int) (w : List Letter) : score center x w=score center y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih => exact congrArg (_+·) (ih (x+shift a) (y+shift a))

theorem wp_center {w : List Letter} (ok : WordProblem w) (x : Int) : score center x w=0 :=
  (center_independent x 0 w).trans ok.2

def UnitSteps (q : Int→Letter→Int) := ∀ x t, -1≤q x t ∧ q x t≤1

theorem edge_unit (i : Int) : UnitSteps (edge i) := by
  intro x t
  cases t with
  | a s => cases s <;> simp [edge,sign] <;> split <;> decide
  | b _ | t _ => change -1 ≤ (0 : Int) ∧ (0 : Int) ≤ 1; decide

theorem center_unit : UnitSteps center := by
  intro x t
  cases t with
  | a _ | b _ => change -1 ≤ (0 : Int) ∧ (0 : Int) ≤ 1; decide
  | t s => cases s <;> simp [center,sign]

theorem word_bound (q : Int→Letter→Int) (one : UnitSteps q) (x : Int) (w : List Letter) :
    -(w.length : Int)≤score q x w ∧ score q x w≤(w.length : Int) := by
  induction w generalizing x with
  | nil => simp [score]
  | cons t w ih =>
    have a := one x t
    have b := ih (x+shift t)
    simp only [score,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int]
    omega

/-- Every prefix of the test word stays within [0,M]. -/
def Slab (M : Nat) (w : List Letter) : Prop :=
  ∀ u v, w=u++v → 0≤height 0 u ∧ height 0 u≤(M : Int)

theorem slab_piece {M : Nat} {w u v t : List Letter} (slab : Slab M w) (split : w=u++t++v) :
    -(M : Int)≤height 0 t ∧ height 0 t≤(M : Int) := by
  have a := slab u (t++v) (by simpa [List.append_assoc] using split)
  have b := slab (u++t) v split
  rw [height_append, height_from (height 0 u) t] at b
  omega

end Scanner
end WellNestedWordProblem.ThreeTree
