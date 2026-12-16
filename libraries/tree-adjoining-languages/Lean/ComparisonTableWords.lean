import VaryingComparisons
import GrammarDifferences
import ParentCosets
import InterchangeTable

namespace TreeAdjoiningLanguages.ComparisonTableWords

open MullerSchupp.GroupComparisons TreeAdjoiningLanguages.VaryingComparisons MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.InterchangeTable
open MullerSchupp.ParentCosets (Subgroup)
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

structure Symmetric (ev : T → G) where
  bar : T → T
  inverse : ∀ a, ev (bar a) = ι (ev a)

def Symmetric.inverseWord (s : Symmetric ev) (w : List T) := w.reverse.map s.bar

@[simp] theorem Symmetric.inverse_length (s : Symmetric ev) (w : List T) :
    (s.inverseWord w).length = w.length := by simp [Symmetric.inverseWord]

@[simp] theorem Symmetric.inverse_eval (s : Symmetric ev) (w : List T) :
    read ev (s.inverseWord w) = ι (read ev w) := by
  induction w with
  | nil =>
    exact MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul (𝟙 : G))
  | cons a w ih =>
    simp only [Symmetric.inverseWord,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      read_append] at *
    rw [ih,MullerSchupp.GrammarDifferences.read,read_nil,GroupLaw.mul_one,s.inverse,MullerSchupp.GrammarDifferences.read,MullerSchupp.PathGrowth.inv_product]

structure Pool (ev : T → G) (H : Subgroup G) where
  values : List G
  distinct : values.Nodup
  inside : ∀ x ∈ values, H.mem x
  width : Nat
  zero : List T
  zero_length : zero.length = width
  zero_eval : read ev zero = 𝟙
  rep : G → List T
  rep_length : ∀ x ∈ values, (rep x).length = width
  rep_eval : ∀ x ∈ values, read ev (rep x) = x

def Pool.word {H : Subgroup G} (P : Pool ev H) (g : G) (b : Bool) := if b then P.rep g else P.zero

@[simp] theorem Pool.word_eval {H : Subgroup G} (P : Pool ev H) {g : G} (hg : g ∈ P.values) (b : Bool) :
    read ev (P.word g b) = bitValue g b := by
  cases b <;> simp [Pool.word,bitValue,P.rep_eval _ hg,P.zero_eval]

@[simp] theorem Pool.word_length {H : Subgroup G} (P : Pool ev H) {g : G} (hg : g ∈ P.values) (b : Bool) :
    (P.word g b).length = P.width := by cases b <;> simp [Pool.word,P.rep_length _ hg,P.zero_length]

private theorem bit_mem {H : Subgroup G} {g : G} (hg : H.mem g) (b : Bool) : H.mem (bitValue g b) := by
  cases b <;> first | exact hg | exact H.one

private theorem read_flat {I : Type} (cols : List I) (w : I → List T) :
    read ev (cols.flatMap w) = wordProduct (cols.map fun i => read ev (w i)) := by
  induction cols with
  | nil => rfl
  | cons i cols ih => simp [wordProduct,ih]

private theorem split_cells {I : Type} (cols : List I) (a b : I → List T)
    (cross : ∀ i j, read ev (b i) ⋆ read ev (a j) = read ev (a j) ⋆ read ev (b i)) :
    read ev (cols.flatMap fun i => a i ++ b i) =
     wordProduct (cols.map fun i => read ev (a i)) ⋆ wordProduct (cols.map fun i => read ev (b i)) := by
  rw [read_flat]
  let cells := cols.map fun i => (read ev (a i),read ev (b i))
  have rearrange := two_lane_product cells (by
    intro p hp q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
    exact cross i j)
  simpa [cells,List.map_map,Function.comp_def] using rearrange

def mirror {m : Nat} (b : Fin m → Bool) (c : Fin m) := b c.rev

private theorem mirror_eq {m : Nat} {a b : Fin m → Bool} : mirror a = mirror b ↔ a = b := by
  constructor
  · intro e; funext i; simpa [mirror] using congrFun e i.rev
  · rintro rfl; rfl

abbrev asc (m : Nat) := List.finRange m
abbrev desc (m : Nat) := (asc m).reverse

private theorem ascending {m : Nat} (g : Fin m → G) (b : Fin m → Bool) :
    wordProduct ((asc m).map fun c => bitValue (g c) (b c)) = rowValue g b := by
  unfold rowValue
  congr 1
  change (List.ofFn id).map _ = _
  rw [List.map_ofFn]; rfl

private theorem descending {m : Nat} (g : Fin m → G) (b : Fin m → Bool) :
    wordProduct ((desc m).map fun c => bitValue (g c.rev) (b c)) = rowValue g (mirror b) := by
  unfold desc
  rw [List.finRange_reverse,List.map_map]
  simpa [Function.comp_def,mirror] using ascending g (mirror b)

private theorem inverse_sequence {I : Type} (cols : List I) (f : I → G) :
    wordProduct (cols.reverse.map fun i => ι (f i)) = ι (wordProduct (cols.map f)) := by
  simpa [← List.map_reverse,List.map_map,Function.comp_def] using inverse_reading (cols.map f)

private theorem neutral_product {I : Type} (cols : List I) :
    wordProduct (cols.map fun _ => (𝟙 : G)) = 𝟙 := by
  induction cols with
  | nil => rfl
  | cons _ _ ih => simp [wordProduct,ih]

variable {H K : Subgroup G} (sym : Symmetric ev) (P : Pool ev H) (Q : Pool ev K)
variable {m : Nat} (f : Four m P.values Q.values)

def rowOrder (m : Nat) (r : Row) := if r.val = 1 ∨ r.val = 3 then desc m else asc m

theorem order_perm (m : Nat) (r : Row) : (rowOrder m r).Perm (List.finRange m) := by
  unfold rowOrder
  split <;> first | apply List.reverse_perm | apply List.Perm.refl

def code (r : Row) (c : Fin m) (b : Bool) : List T :=
  match r.val with
  | 0 => P.word (f.first c) b ++ Q.zero
  | 1 => sym.inverseWord (P.word (f.first c) b) ++ Q.word (f.second c.rev) b
  | 2 => sym.inverseWord (Q.word (f.second c.rev) b) ++ P.word (f.third c) b
  | 3 => sym.inverseWord (P.word (f.third c) b) ++ Q.word (f.fourth c.rev) b
  | _ => sym.inverseWord (Q.word (f.fourth c.rev) b) ++ P.zero

private theorem five (r : Row) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by
  obtain ⟨n,h⟩ := r
  have values : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases values with rfl|rfl|rfl|rfl|rfl <;> decide +revert

theorem code_length (r : Row) (c : Fin m) (b : Bool) :
    (code sym P Q f r c b).length = P.width + Q.width := by
  rcases five r with rfl|rfl|rfl|rfl|rfl <;>
    simp only [code, show (3 : Row).val = 3 from rfl,show (0 : Row).val = 0 from rfl,show (1 : Row).val = 1 from rfl,show (2 : Row).val = 2 from rfl,show (4 : Row).val = 4 from rfl,List.length_append,Symmetric.inverse_length] <;> simp [f.inFirst,f.inSecond,f.inThird,f.inFourth,P.zero_length,Q.zero_length,Nat.add_comm]

private theorem lane_read {A B : Subgroup G} {I : Type} (cols : List I) (a b : I → List T)
    (cross : ∀ x, A.mem x → ∀ y, B.mem y → x ⋆ y = y ⋆ x)
    (memA : ∀ i, A.mem (read ev (a i))) (memB : ∀ i, B.mem (read ev (b i))) :
    read ev (cols.flatMap fun i => a i ++ b i) =
    wordProduct (cols.map fun i => read ev (a i)) ⋆ wordProduct (cols.map fun i => read ev (b i)) :=
  split_cells cols a b (fun i j => (cross _ (memA j) _ (memB i)).symm)

variable (cross : ∀ x, H.mem x → ∀ y, K.mem y → x ⋆ y = y ⋆ x)

include cross

private theorem row0 (b : Fin m → Bool) :
    read ev ((asc m).flatMap fun c => code sym P Q f 0 c (b c)) = rowValue f.first b := by
  change read ev ((asc m).flatMap fun c => P.word (f.first c) (b c) ++ Q.zero) = _
  rw [lane_read _ _ _ cross (by intro i; rw [P.word_eval (f.inFirst i)]; exact bit_mem (P.inside _ (f.inFirst i)) _)
    (by intro i; rw [Q.zero_eval]; exact K.one)]
  simp [P.word_eval,f.inFirst,Q.zero_eval,neutral_product,ascending]

private theorem odd_row (g k : Fin m → G) (mg : ∀ c, g c ∈ P.values) (mk : ∀ c, k c ∈ Q.values)
    (b : Fin m → Bool) :
    read ev ((desc m).flatMap fun c => sym.inverseWord (P.word (g c) (b c)) ++ Q.word (k c.rev) (b c)) =
    ι (rowValue g b) ⋆ rowValue k (mirror b) := by
  rw [lane_read _ _ _ cross (by intro i; rw [sym.inverse_eval,P.word_eval (mg i)]; exact H.inv (bit_mem (P.inside _ (mg i)) _))
    (by intro i; rw [Q.word_eval (mk i.rev)]; exact bit_mem (Q.inside _ (mk _)) _)]
  simp only [sym.inverse_eval,P.word_eval (mg _),Q.word_eval (mk _)]
  rw [descending]
  congr 1
  rw [inverse_sequence,ascending]

private theorem reverse_cross : ∀ y, K.mem y → ∀ x, H.mem x → y ⋆ x = x ⋆ y :=
  fun y hy x hx => (cross x hx y hy).symm

private theorem even_row (g k : Fin m → G) (mg : ∀ c, g c ∈ Q.values) (mk : ∀ c, k c ∈ P.values)
    (b : Fin m → Bool) :
    read ev ((asc m).flatMap fun c => sym.inverseWord (Q.word (g c.rev) (b c)) ++ P.word (k c) (b c)) =
    ι (rowValue g (mirror b)) ⋆ rowValue k b := by
  rw [lane_read _ _ _ (reverse_cross cross) (by intro i; rw [sym.inverse_eval,Q.word_eval (mg i.rev)]; exact K.inv (bit_mem (Q.inside _ (mg _)) _))
    (by intro i; rw [P.word_eval (mk i)]; exact bit_mem (P.inside _ (mk _)) _)]
  simp only [sym.inverse_eval,Q.word_eval (mg _),P.word_eval (mk _)]
  rw [ascending]
  congr 1
  have rev := inverse_sequence (desc m) (fun c => bitValue (g c.rev) (b c))
  simpa only [List.reverse_reverse,descending] using rev

private theorem row4 (b : Fin m → Bool) :
    read ev ((asc m).flatMap fun c => code sym P Q f 4 c (b c)) = ι (rowValue f.fourth (mirror b)) := by
  change read ev ((asc m).flatMap fun c => sym.inverseWord (Q.word (f.fourth c.rev) (b c)) ++ P.zero) = _
  rw [lane_read _ _ _ (reverse_cross cross) (by intro i; rw [sym.inverse_eval,Q.word_eval (f.inFourth _)]; exact K.inv (bit_mem (Q.inside _ (f.inFourth _)) _))
    (by intro i; rw [P.zero_eval]; exact H.one)]
  simp only [sym.inverse_eval,Q.word_eval (f.inFourth _),P.zero_eval,neutral_product,GroupLaw.mul_one]
  simpa only [List.reverse_reverse,descending] using inverse_sequence (desc m) (fun c => bitValue (f.fourth c.rev) (b c))

theorem exact_table (b : TreeAdjoiningLanguages.InterchangeTable.Bits m) :
    read ev (tableWord (rowOrder m) (code sym P Q f) b) = 𝟙 ↔ columnConstant b := by
  let R (i : Row) := ((rowOrder m i).flatMap fun c => code sym P Q f i c (b i c))
  have tab : tableWord (rowOrder m) (code sym P Q f) b = R 0 ++ R 1 ++ R 2 ++ R 3 ++ R 4 := by
    unfold tableWord
    rw [show List.finRange 5 = [0,1,2,3,4] from rfl]
    simp [R]
  have e0 : read ev (R 0) = _ := row0 sym P Q f cross (b 0)
  have e1 : read ev (R 1) = _ := odd_row sym P Q cross _ _ f.inFirst f.inSecond (b 1)
  have e2 : read ev (R 2) = _ := even_row sym P Q cross _ _ f.inSecond f.inThird (b 2)
  have e3 : read ev (R 3) = _ := odd_row sym P Q cross _ _ f.inThird f.inFourth (b 3)
  have e4 : read ev (R 4) = _ := row4 sym P Q f cross (b 4)
  rw [tab]
  simp only [read_append,e0,e1,e2,e3,e4]
  have checked := f.check (b 0) (b 1) (mirror (b 1)) (mirror (b 2)) (b 2) (b 3) (mirror (b 3)) (mirror (b 4))
  simp only [difference,GroupLaw.assoc,mirror_eq] at checked
  simp only [GroupLaw.assoc]
  rw [checked]
  constructor
  · rintro ⟨a,bb,c,d⟩ r i
    rcases five r with rfl|rfl|rfl|rfl|rfl <;> simp [a,bb,c,d]
  · intro equal
    have row (r : Row) : b r = b 0 := funext (equal r)
    exact ⟨(row 1).symm,(row 1).trans (row 2).symm,(row 2).trans (row 3).symm,(row 3).trans (row 4).symm⟩

end TreeAdjoiningLanguages.ComparisonTableWords
