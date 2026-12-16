import HeadDistortion
import HeadInverseHom
import CenterCommensurator

/-! Cyclic undistortion for an arbitrary element of a head-grammar word
problem, measured in the original generating alphabet. -/
namespace TreeAdjoiningLanguages.HeadCyclicDistortion

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences MullerSchupp.HeadSimulation MullerSchupp.CenterGeometry MullerSchupp.ParentCosets
variable {G N T U : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

theorem eval_inverse (ev : T → G) (v : U → G) (f : U → List T) (value : ∀ a, read ev (f a)=v a)
    (w : List U) : read ev (w.flatMap f)=read v w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.flatMap_cons,read_append,value,MullerSchupp.GrammarDifferences.read,ih]

theorem exact_inverse (ev : T → G) {h : HeadRules N T} {s : N} (wp : WordProblem ev h s)
    (v : U → G) (us : List U) (all : ∀ a, a ∈ us) (f : U → List T) (value : ∀ a, read ev (f a)=v a) :
    WordProblem v (MullerSchupp.HeadInverseHom.inverse h s us f) .root := by
  intro w
  exact (MullerSchupp.HeadInverseHom.root_exact h s us all f w).trans ((wp _).trans (by rw [eval_inverse ev v f value]))

def extended (ev : T → G) (z : G) : Sum T Bool → G
  | .inl a => ev a
  | .inr true => z
  | .inr false => ι z

theorem read_inl (ev : T → G) (z : G) (w : List T) :
    read (extended ev z) (w.map Sum.inl)=read ev w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [MullerSchupp.GrammarDifferences.read,extended,ih]

def extend {ev : T → G} (m : Marking ev) (z : G) : Marking (extended ev z) where
  letters := (Sum.inr true)::(Sum.inr false)::m.letters.map Sum.inl
  all a := by
    cases a with
    | inl a => simp [m.all a]
    | inr b => cases b <;> simp
  symmetric a := by
    cases a with
    | inl a => obtain ⟨b,eq⟩ := m.symmetric a; exact ⟨.inl b,eq⟩
    | inr b =>
      cases b with
      | false => exact ⟨.inr true,(MullerSchupp.PathGrowth.inv_invol z).symm⟩
      | true => exact ⟨.inr false,rfl⟩
  generates x := by
    obtain ⟨w,eq⟩ := m.generates x; exact ⟨w.map Sum.inl,(read_inl _ _ _).trans eq⟩

theorem shorter {ev : T → G} (m : Marking ev) (z x : G) : (extend m z).norm.len x ≤ m.norm.len x := by
  obtain ⟨w,rep,len⟩ := m.shortest x
  have bound := (extend m z).read_le (w.map Sum.inl)
  rwa [read_inl,rep,List.length_map,len] at bound

theorem arbitrary_linear {ev : T → G} (m : Marking ev) {h : HeadRules N T} {s : N}
    (wp : WordProblem ev h s) (ns : List N) (covers : ∀ x, x ∈ ns) (z : G) (inf : InfiniteOrder z) :
    ∃ C I : Nat, ∀ n, n ≤ I+C*m.norm.len (pow z n) := by
  classical
  let mz := extend m z
  let code (a : Sum T Bool) := Classical.choose (m.generates (extended ev z a))
  have value (a) : read ev (code a)=extended ev z a := Classical.choose_spec (m.generates _)
  let names := MullerSchupp.HeadInverseHom.names ns (MullerSchupp.HeadInverseHom.values mz.letters code).attach m.letters mz.letters
  have all := MullerSchupp.HeadInverseHom.names_cover ns (MullerSchupp.HeadInverseHom.values mz.letters code).attach m.letters mz.letters
    covers (List.mem_attach _) m.all mz.all
  have exact := exact_inverse ev wp (extended ev z) mz.letters mz.all code value
  obtain ⟨C,I,bound⟩ := TreeAdjoiningLanguages.HeadDistortion.marked_linear mz exact names all inf (.inr false) rfl
  refine ⟨C,I,?_⟩
  intro n
  exact Nat.le_trans (bound n) (Nat.add_le_add_left (Nat.mul_le_mul_left C (shorter m z (pow z n))) I)

theorem local_vc {ev : T → G} (m : Marking ev) {h : HeadRules N T} {s : N}
    (wp : WordProblem ev h s) (ns : List N) (covers : ∀ x, x ∈ ns)
    (center : MullerSchupp.CenterCommensurator.CentralFiniteIndex G) (z : G) (inf : InfiniteOrder z) :
    MullerSchupp.CheckedPathLanguages.LocallyVC (commensurator z) := by
  obtain ⟨C,I,linear⟩ := arbitrary_linear m wp ns covers z inf
  exact MullerSchupp.CenterCommensurator.local_vc center m.norm z inf linear

end TreeAdjoiningLanguages.HeadCyclicDistortion
