import WNGeometryRelativeMoves
import WNGeometryElectricConsequences

/-! Properness of forbidden-tag balls yields a finite alphabet for all
bounded isolated cycles. The remaining short cycles have two occurrences
of the same peripheral tag in the same left coset. -/
namespace WellNestedWordProblem.Geometry.Electric
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read read_append)
open WellNestedWordProblem.Geometry.Relative
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left'

def Legal (ev : T→G) (A : Axes G J I) (j : J) (x : G) : List (Tagged T A) → Prop
  | [] => True
  | t::w => (match t with
    | .ordinary _ | .inverseOrdinary _ => True
    | .peripheral k _ _ => k=j → ¬Peripheral A j x) ∧ Legal ev A j (x⋆value ev t) w

private theorem legal_detour (m : Marking ev) (P : Presentation A) (j : J)
    (w : List (Tagged T A)) (x : G) (legal : Legal ev A j x w) :
    Detour (withMarking m P) j x (x⋆read (value ev) w) w.length := by
  induction w generalizing x with
  | nil => simpa using Detour.nil (P:=withMarking m P) (j:=j) x
  | cons t w ih =>
    have tail := ih (x⋆value ev t) legal.2
    cases t with
    | ordinary t =>
      have mem : ev t∈(withMarking m P).ordinary := List.mem_map.mpr ⟨t,m.all t,rfl⟩
      simpa [MullerSchupp.GrammarDifferences.read,value,GroupLaw.assoc] using Detour.ordinary (ev t) mem tail
    | inverseOrdinary t =>
      have mem : ι (ev t)∈(withMarking m P).ordinary :=
        m.list_symmetric _ (List.mem_map.mpr ⟨t,m.all t,rfl⟩)
      simpa [MullerSchupp.GrammarDifferences.read,value,GroupLaw.assoc] using Detour.ordinary (ι (ev t)) mem tail
    | peripheral k g h =>
      simpa [MullerSchupp.GrammarDifferences.read,value,GroupLaw.assoc] using Detour.peripheral k g h legal.1 tail

private theorem forbidden_split (j : J) (w : List (Tagged T A)) (x : G) (bad : ¬Legal ev A j x w) :
    ∃ (pre post : List (Tagged T A)) (g : G) (hg : Peripheral A j g),
      w=pre++(.peripheral j g hg)::post ∧ Peripheral A j (x⋆read (value ev) pre) := by
  classical
  induction w generalizing x with
  | nil => exact False.elim (bad trivial)
  | cons t w ih =>
    by_cases tail : Legal ev A j (x⋆value ev t) w
    · cases t with
      | ordinary | inverseOrdinary => exact False.elim (bad ⟨trivial,tail⟩)
      | peripheral i g hg =>
        have illegal : ¬(i=j → ¬Peripheral A j x) := fun ok => bad ⟨ok,tail⟩
        obtain rfl : i=j := Classical.byContradiction (fun ne => illegal (fun eq => False.elim (ne eq)))
        have hits : Peripheral A i x := Classical.byContradiction (fun no => illegal (fun _ => no))
        exact ⟨[],w,g,hg,rfl,by simpa using hits⟩
    · obtain ⟨pre,post,g,hg,eq,hit⟩ := ih (x⋆value ev t) tail
      exact ⟨t::pre,post,g,hg,by simp [eq],by simpa [MullerSchupp.GrammarDifferences.read,GroupLaw.assoc] using hit⟩

/-- Cyclically place one peripheral edge first. A second occurrence of
the same tag starts in its coset precisely when the intervening product
is a member of that subgroup. -/
def Paired (ev : T→G) (w : List (Tagged T A)) : Prop :=
  ∃ (pre post mid tail : List (Tagged T A)) (j : J) (h k : G)
    (hh : Peripheral A j h) (hk : Peripheral A j k),
    w=pre++(.peripheral j h hh)::post ∧
    post++pre=mid++(.peripheral j k hk)::tail ∧ Peripheral A j (read (value ev) mid)

theorem finite_isolated (m : Marking ev) (P : Presentation A) (K : Nat)
    (proper : ∀ j, ∃ es : List G, ∀ h, Peripheral A j h →
      (∃ n, n≤K ∧ Detour (withMarking m P) j 𝟙 h n) → h∈es) :
    ∃ pool : List (Tagged T A), ∀ w, w.length≤K → read (value ev) w=𝟙 →
      (∀ t∈w, t∈pool) ∨ Paired ev w := by
  classical
  let es j := (proper j).choose
  let per (j : J) (h : G) : Option (Tagged T A) :=
    if hh : Peripheral A j h then some (.peripheral j h hh) else none
  let alphabet : List (Tagged T A) := m.letters.map Tagged.ordinary ++ m.letters.map Tagged.inverseOrdinary
  let pool := alphabet ++ P.tags.flatMap (fun j => (es j).filterMap (per j))
  refine ⟨pool,fun w short null => ?_⟩
  by_cases good : ∀ t∈w, t∈pool
  · exact Or.inl good
  right
  push Not at good
  obtain ⟨t,tw,notIn⟩ := good
  cases t with
  | ordinary t => exact False.elim (notIn (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t,m.all t,rfl⟩))))
  | inverseOrdinary t => exact False.elim (notIn (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t,m.all t,rfl⟩))))
  | peripheral j h hh =>
    obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp tw
    have rot : h⋆read (value ev) (post++pre)=𝟙 := by
      have null' := null
      rw [eq,read_append,MullerSchupp.GrammarDifferences.read] at null'
      have h' := MullerSchupp.PathGrowth.inv_unique null'
      simpa [read_append,value,←GroupLaw.assoc,h'] using
        (show (h⋆read (value ev) post)⋆read (value ev) pre=𝟙 from by rw [show h⋆read (value ev) post=ι (read (value ev) pre) from h']; simp)
    have bad : ¬Legal ev A j h (post++pre) := by
      intro yes
      have path := legal_detour m P j _ h yes
      rw [rot] at path
      have size : (post++pre).length≤K := by rw [eq] at short; simp only [List.length_append,List.length_cons] at *; omega
      have mem := (proper j).choose_spec h hh ⟨_,size,path.reverse⟩
      exact notIn (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,P.allTags j,
        List.mem_filterMap.mpr ⟨h,mem,by simp [per,hh]⟩⟩))
    obtain ⟨mid,tail,k,hk,split,inside⟩ := forbidden_split j _ h bad
    exact ⟨pre,post,mid,tail,j,h,k,hh,hk,eq,split,by
      simpa using (P.subgroup j).mult ((P.subgroup j).inverse hh) inside⟩

#print axioms finite_isolated
end WellNestedWordProblem.Geometry.Electric
