import SurfaceMCFGGroup

/-! Two-sheeted Schreier rewriting. The action of the base group on the two
cosets is recorded in an explicit wreath product. -/

namespace WellNestedWordProblem.SurfaceMCFG.Cayley
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Hom)
open MullerSchupp.PathGrowth
open MullerSchupp.GrammarDifferences (read)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] inv_product inv_invol inv_left inv_left'

structure Sheets (G : Type) where
  flip : Bool
  first : G
  second : G

@[ext] theorem Sheets.ext {x y : Sheets G} (f : x.flip=y.flip) (a : x.first=y.first) (b : x.second=y.second) :
    x=y := by cases x; cases y; simp_all

def Sheets.unit [GroupLaw G] : Sheets G := ⟨false,𝟙,𝟙⟩
def Sheets.product [GroupLaw G] (x y : Sheets G) : Sheets G :=
  ⟨x.flip^^y.flip,x.first ⋆ (if x.flip then y.second else y.first),x.second ⋆ (if x.flip then y.first else y.second)⟩
def Sheets.inverse [GroupLaw G] (x : Sheets G) : Sheets G :=
  ⟨x.flip,ι(if x.flip then x.second else x.first),ι(if x.flip then x.first else x.second)⟩

instance sheetGroup [GroupLaw G] : GroupLaw (Sheets G) where
  one := Sheets.unit
  mul := Sheets.product
  inv := Sheets.inverse
  assoc x y z := by cases a : x.flip <;> cases b : y.flip <;> cases c : z.flip <;>
    ext <;> simp [Sheets.product,a,b,c,GroupLaw.assoc]
  one_mul x := by ext <;> simp [Sheets.product,Sheets.unit]
  mul_one x := by cases e : x.flip <;> ext <;> simp [Sheets.product,Sheets.unit,e]
  mul_inv x := by cases e : x.flip <;> ext <;> simp [Sheets.product,Sheets.unit,Sheets.inverse,e]
  inv_mul x := by cases e : x.flip <;> ext <;> simp [Sheets.product,Sheets.unit,Sheets.inverse,e]

def fixed (x y : G) : Sheets G := ⟨false,x,y⟩
def exchange (x y : G) : Sheets G := ⟨true,x,y⟩

private theorem inv_unit {G : Type} [GroupLaw G] : ι(𝟙 : G)=𝟙 := (inv_unique (by simp)).symm

@[simp] theorem fixed_mul [GroupLaw G] (a b c d : G) : fixed a b ⋆ fixed c d=fixed (a ⋆ c) (b ⋆ d) := rfl
@[simp] theorem exchange_mul [GroupLaw G] (a b c d : G) : exchange a b ⋆ fixed c d=exchange (a ⋆ d) (b ⋆ c) := rfl
@[simp] theorem mul_exchange [GroupLaw G] (a b c d : G) : fixed a b ⋆ exchange c d=exchange (a ⋆ c) (b ⋆ d) := rfl
@[simp] theorem exchange_twice [GroupLaw G] (a b c d : G) : exchange a b ⋆ exchange c d=fixed (a ⋆ d) (b ⋆ c) := rfl
@[simp] theorem fixed_inv [GroupLaw G] (a b : G) : ι(fixed a b)=fixed (ι a) (ι b) := rfl
@[simp] theorem exchange_inv [GroupLaw G] (a b : G) : ι(exchange a b)=exchange (ι b) (ι a) := rfl
@[simp] theorem fixed_unit [GroupLaw G] : fixed (𝟙:G) 𝟙=𝟙 := rfl
theorem fixed_comm [GroupLaw G] (a b c d : G) : comm (fixed a b) (fixed c d)=fixed (comm a c) (comm b d) := by simp [comm]
theorem first_comm [GroupLaw G] (x b c : G) :
    comm (exchange 𝟙 x) (fixed b (ι c ⋆ b))=fixed (ι c) (comm x b ⋆ c) := by
  simp [comm,GroupLaw.assoc,inv_unit]

def prodG [GroupLaw G] : List G→G
  | [] => 𝟙
  | x::xs => x ⋆ prodG xs
theorem prodG_append [GroupLaw G] (l r : List G) : prodG (l++r)=prodG l ⋆ prodG r := by
  induction l with | nil => simp [prodG] | cons x l ih => simp [prodG,ih,GroupLaw.assoc]
theorem prodG_map [GroupLaw G] [GroupLaw H] (h : Hom G H) (l : List G) :
    prodG (l.map h.map)=h.map (prodG l) := by
  induction l with | nil => simp [prodG,h.unit] | cons x l ih => simp [prodG,h.mult,ih]
theorem prodG_conj [GroupLaw G] (t : G) (l : List G) : prodG (l.map (conj t))=conj t (prodG l) := by
  induction l with | nil => simp [prodG,conj] | cons x l ih => simp [prodG,ih,conj_mul]
theorem prodG_fixed [GroupLaw G] (xs : List A) (f h : A→G) :
    prodG (xs.map (fun i => fixed (f i) (h i)))=fixed (prodG (xs.map f)) (prodG (xs.map h)) := by
  induction xs with | nil => rfl | cons a xs ih => simp [prodG,ih]

def grpBlocks [GroupLaw G] (gen : Axis g→G) (is : List (Fin g)) :=
  prodG (is.map (fun i => comm (gen (.inl i)) (gen (.inr i))))

theorem read_rel [GroupLaw G] (gen : Axis g→G) :
    read (signedGen gen) (relator g)=grpBlocks gen (List.finRange g) := by
  have aux (n : Nat) (h : n≤g) : read (signedGen gen) (relPrefix g n h)=
      grpBlocks gen ((List.finRange n).map (fun i => (⟨i.val,by omega⟩ : Fin g))) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [relPrefix,MullerSchupp.GrammarDifferences.read_append,read_handle,ih (by omega),List.finRange_succ_last]
      simp [grpBlocks,List.map_map,Function.comp_def,prodG_append,prodG]
  simpa [relator] using aux g (Nat.le_refl _)

def old (j : Fin k) : Fin (k+1) := ⟨j+1,by omega⟩
def sheet0 (j : Fin k) : Fin (2*k+1) := ⟨j+1,by omega⟩
def sheet1 (j : Fin k) : Fin (2*k+1) := ⟨k+j+1,by omega⟩

theorem handles_low (k : Nat) : List.finRange (k+1)=0::(List.finRange k).map old := List.finRange_succ

theorem handles_high (k : Nat) : List.finRange (2*k+1)=
    0::((List.finRange k).map sheet0++(List.finRange k).map sheet1) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi _
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_finRange,List.getElem_cons_succ]
      by_cases small : i<k
      · rw [List.getElem_append_left (by simpa using small),List.getElem_map,List.getElem_finRange]
        rfl
      · rw [List.getElem_append_right (by simp; omega),List.getElem_map,List.getElem_finRange]
        apply Fin.ext
        simp [sheet1]; omega

end WellNestedWordProblem.SurfaceMCFG.Cayley
