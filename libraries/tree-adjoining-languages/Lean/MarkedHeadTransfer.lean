import HeadInverseHom
import HeadLanguage
import CenterQuotient
import ComparisonTableWords
import IntrinsicWeakGrowth

namespace TreeAdjoiningLanguages.MarkedHeadTransfer

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.HeadLanguage MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences MullerSchupp.CenterGeometry MullerSchupp.ParentCosets
open MullerSchupp.CheckedPathLanguages (Generated)
open MullerSchupp.CenterCommensurator (subgroupOn)
variable {G K T U : Type} [GroupLaw G] [GroupLaw K]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

noncomputable def alphabet {ev : T → G} (m : Marking ev) : TreeAdjoiningLanguages.IntrinsicWeakGrowth.Alphabet ev where
  bar a := (m.symmetric a).choose
  inverse a := (m.symmetric a).choose_spec
  letters := m.letters
  allLetters := m.all
  generates := m.generates

theorem inverse_head {L : List T → Prop} (original : IsHeadLanguage L) (ts : List T) (ht : ∀ t, t ∈ ts)
    (us : List U) (hu : ∀ u, u ∈ us) (f : U → List T) : IsHeadLanguage (fun w => L (w.flatMap f)) := by
  obtain ⟨n,h,s,exact⟩ := original
  apply of_named (MullerSchupp.HeadInverseHom.inverse h s us f) .root
    (MullerSchupp.HeadInverseHom.names (List.finRange n) (MullerSchupp.HeadInverseHom.values us f).attach ts us)
    (MullerSchupp.HeadInverseHom.names_cover _ _ _ _ List.mem_finRange (List.mem_attach _) ht hu)
  intro w
  exact (MullerSchupp.HeadInverseHom.root_exact h s us hu f w).trans (exact _)

theorem pull_marking {ev : T → G} (m : Marking ev) {value : U → K} (a : Marking value)
    (π : Hom K G) (inject : ∀ {x y}, π.map x=π.map y → x=y)
    (tal : IsHeadLanguage (fun w => read ev w=𝟙)) : IsHeadLanguage (fun w => read value w=𝟙) := by
  let f (t : U) := (m.generates (π.map (value t))).choose
  have repr (t : U) : read ev (f t)=π.map (value t) := (m.generates _).choose_spec
  have eval (w : List U) : read ev (w.flatMap f)=π.map (read value w) := by
    induction w with
    | nil => exact π.unit.symm
    | cons t w ih => simp only [List.flatMap_cons,read_append,MullerSchupp.GrammarDifferences.read,π.mult,ih,repr]
  obtain ⟨n,h,s,exact⟩ := inverse_head tal m.letters m.all a.letters a.all f
  refine ⟨n,h,s,?_⟩
  intro w
  rw [exact]
  change (read ev (w.flatMap f) = 𝟙) ↔ read value w = 𝟙
  rw [eval,← π.unit]
  exact ⟨inject,congrArg π.map⟩

inductive Letter (n : Nat) where
  | axis (negative : Bool)
  | gen (i : Fin n) (negative : Bool)
  deriving DecidableEq

def letters (n : Nat) : List (Letter n) :=
  [.axis false,.axis true] ++ (List.finRange n).flatMap (fun i => [.gen i false,.gen i true])

theorem all_letters {n} (a : Letter n) : a ∈ letters n := by
  cases a with
  | axis b => cases b <;> simp [letters]
  | gen i b => cases b <;> simp [letters]

abbrev Carrier (xs : List G) := {g : G // (subgroupOn xs).mem g}

def eval {xs : List G} (axis : Carrier xs) : Letter xs.length → Carrier xs
  | .axis false => axis
  | .axis true => ι axis
  | .gen i false => ⟨xs.get i,Generated.letter (List.get_mem _ i)⟩
  | .gen i true => ι (⟨xs.get i,Generated.letter (List.get_mem _ i)⟩ : Carrier xs)

def flip {n} : Letter n → Letter n
  | .axis b => .axis (!b)
  | .gen i b => .gen i (!b)

theorem eval_flip {xs : List G} (z : Carrier xs) (a : Letter xs.length) :
    eval z (flip a)=ι (eval z a) := by
  cases a with
  | axis b => cases b <;> simp [flip,eval,MullerSchupp.PathGrowth.inv_invol]
  | gen i b => cases b <;> simp [flip,eval,MullerSchupp.PathGrowth.inv_invol]

def marking (xs : List G) (z : Carrier xs) : Marking (eval z) where
  letters := letters xs.length
  all := all_letters
  symmetric a := ⟨flip a,eval_flip z a⟩
  generates x := by
    let π := MullerSchupp.CenterQuotient.includeSubgroup (subgroupOn xs)
    let e (t : Letter xs.length) : G := π.map (eval z t)
    let sym : TreeAdjoiningLanguages.ComparisonTableWords.Symmetric e :=
      ⟨flip,fun t => by dsimp [e]; rw [eval_flip,π.inverse]⟩
    have inside {g : G} (hg : Generated xs g) : ∃ w : List (Letter xs.length), read e w = g := by
      induction hg with
      | one => exact ⟨[],rfl⟩
      | letter h =>
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
        exact ⟨[.gen i false],GroupLaw.mul_one _⟩
      | mul _ _ ih jh =>
        obtain ⟨u,rfl⟩ := ih; obtain ⟨v,rfl⟩ := jh
        exact ⟨u++v,read_append _ _ _⟩
      | inv _ ih =>
        obtain ⟨u,rfl⟩ := ih
        exact ⟨sym.inverseWord u,sym.inverse_eval u⟩
    obtain ⟨w,good⟩ := inside x.property
    refine ⟨w,Subtype.ext ?_⟩
    exact (π.read _ _).trans good

theorem subgroup_head {ev : T → G} (m : Marking ev) (tal : IsHeadLanguage (fun w => read ev w=𝟙))
    (xs : List G) (z : Carrier xs) : IsHeadLanguage (fun w => read (eval z) w=𝟙) :=
  pull_marking m (marking xs z) (MullerSchupp.CenterQuotient.includeSubgroup (subgroupOn xs))
    (fun eq => Subtype.ext eq) tal

end TreeAdjoiningLanguages.MarkedHeadTransfer
