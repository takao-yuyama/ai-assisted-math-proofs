import WNGeometryRelativeFilling

/-! Elementary relative-presentation derivations. Peripheral multiplication
and free cancellation have cost zero, and a chosen mixed relator has
cost one. Horizontal and vertical compositions add their costs. -/
namespace WellNestedWordProblem.Geometry.Electric
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read read_append)
open WellNestedWordProblem.Geometry.Relative
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left' MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product
@[local simp] private theorem inv_unit : ι (𝟙 : G)=𝟙 := (MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul _)).symm

def inverseTag (_m : Marking ev) (P : Presentation A) : Tagged T A → Tagged T A
  | .ordinary t => .inverseOrdinary t
  | .inverseOrdinary t => .ordinary t
  | .peripheral j g h => .peripheral j (ι g) ((P.subgroup j).inverse h)

@[simp] theorem value_inverse (m : Marking ev) (P : Presentation A) (t : Tagged T A) :
    value ev (inverseTag m P t)=ι(value ev t) := by
  cases t with
  | ordinary s => rfl
  | inverseOrdinary s => exact (MullerSchupp.PathGrowth.inv_invol _).symm
  | peripheral => rfl

@[simp] theorem double_inverseTag (m : Marking ev) (P : Presentation A) (t : Tagged T A) :
    inverseTag m P (inverseTag m P t)=t := by
  cases t with
  | ordinary => rfl
  | inverseOrdinary => rfl
  | peripheral j g h => simp [inverseTag]

def reverseTags (m : Marking ev) (P : Presentation A) (w : List (Tagged T A)) :=
  w.reverse.map (inverseTag m P)

@[simp] theorem read_reverseTags (m : Marking ev) (P : Presentation A) (w : List (Tagged T A)) :
    read (value ev) (reverseTags m P w)=ι(read (value ev) w) := by
  induction w with
  | nil => simp [reverseTags]
  | cons t w ih =>
    simp only [reverseTags,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,read_append,
      MullerSchupp.GrammarDifferences.read,GroupLaw.mul_one,value_inverse,MullerSchupp.PathGrowth.inv_product] at ih ⊢
    rw [ih]

/-- Algebraic area in a relative presentation, counting only mixed relators. -/
inductive Relation (m : Marking ev) (P : Presentation A) (R : List (Tagged T A) → Prop) :
    List (Tagged T A) → List (Tagged T A) → Nat → Prop
  | refl (w) : Relation m P R w w 0
  | sym : Relation m P R a b k → Relation m P R b a k
  | trans : Relation m P R a b k → Relation m P R b c l → Relation m P R a c (k+l)
  | append : Relation m P R a b k → Relation m P R c d l → Relation m P R (a++c) (b++d) (k+l)
  | inverseRight (t) : Relation m P R [t,inverseTag m P t] [] 0
  | inverseLeft (t) : Relation m P R [inverseTag m P t,t] [] 0
  | perMult (j g h) (hg : Peripheral A j g) (hh : Peripheral A j h) :
    Relation m P R [.peripheral j g hg,.peripheral j h hh] [.peripheral j (g⋆h) ((P.subgroup j).mult hg hh)] 0
  | perUnit (j) : Relation m P R [.peripheral j 𝟙 (P.subgroup j).unit] [] 0
  | relator (r) : R r → Relation m P R r [] 1

namespace Relation
variable {m : Marking ev} {P : Presentation A} {R : List (Tagged T A)→Prop}

theorem sound (valid : ∀ w, R w → read (value ev) w=𝟙)
    {a b k} (q : Relation m P R a b k) : read (value ev) a=read (value ev) b := by
  induction q with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | append _ _ ih jh => simp [read_append,ih,jh]
  | inverseRight t => simp [MullerSchupp.GrammarDifferences.read]
  | inverseLeft t => simp [MullerSchupp.GrammarDifferences.read]
  | perMult => simp [MullerSchupp.GrammarDifferences.read,value]
  | perUnit => simp [MullerSchupp.GrammarDifferences.read,value]
  | relator r h => exact valid r h

theorem prefixWord (u : List (Tagged T A)) {a b k} (q : Relation m P R a b k) :
    Relation m P R (u++a) (u++b) k := by simpa using append (refl u) q

theorem suffixWord (u : List (Tagged T A)) {a b k} (q : Relation m P R a b k) :
    Relation m P R (a++u) (b++u) k := by simpa using append q (refl u)

theorem cancelRight (w : List (Tagged T A)) : Relation m P R (w++reverseTags m P w) [] 0 := by
  induction w with
  | nil => exact refl []
  | cons t w ih =>
    have q := prefixWord [t] (suffixWord [inverseTag m P t] ih)
    have done := trans q (inverseRight t)
    simpa [reverseTags,List.append_assoc] using done

theorem cancelLeft (w : List (Tagged T A)) : Relation m P R (reverseTags m P w++w) [] 0 := by
  induction w with
  | nil => exact refl []
  | cons t w ih =>
    have q : Relation m P R (reverseTags m P w++([inverseTag m P t,t]++w)) (reverseTags m P w++w) 0 := by
      simpa using prefixWord (reverseTags m P w) (suffixWord w (inverseLeft (m:=m) (P:=P) (R:=R) t))
    simpa [reverseTags,List.append_assoc] using q.trans ih

theorem rotateNull (a b : List (Tagged T A)) {k : Nat} (q : Relation m P R (b++a) [] k) :
    Relation m P R (a++b) [] k := by
  have left := prefixWord (a++b) (cancelRight (m:=m) (P:=P) (R:=R) a).sym
  have mid := prefixWord a (suffixWord (reverseTags m P a) q)
  have step : Relation m P R (a++b) (a++reverseTags m P a) k := by
    have first : Relation m P R (a++b) (a++((b++a)++reverseTags m P a)) 0 := by
      simpa [List.append_assoc] using left
    simpa using first.trans mid
  simpa using step.trans (cancelRight a)

theorem solveNull (a b : List (Tagged T A)) {k : Nat} (q : Relation m P R (a++reverseTags m P b) [] k) :
    Relation m P R a b k := by
  have first := prefixWord a (cancelLeft (m:=m) (P:=P) (R:=R) b).sym
  have second := suffixWord b q
  have first' : Relation m P R a ((a++reverseTags m P b)++b) 0 := by
    simpa [List.append_assoc] using first
  simpa using first'.trans second

end Relation
#print axioms Relation.sound
end WellNestedWordProblem.Geometry.Electric
