import ProductGridObstruction
import CentralFactorQuotient
import MarkedHeadTransfer
import ReducedHead

namespace TreeAdjoiningLanguages.CommutingFactorGrid
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets MullerSchupp.GrammarDifferences MullerSchupp.HeadSimulation MullerSchupp.HeadLanguage MullerSchupp.CenterGeometry
open TreeAdjoiningLanguages.ProductGrid TreeAdjoiningLanguages.CentralFactor TreeAdjoiningLanguages.NilpotentCenterReduction
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

theorem generators {H : Subgroup G} (fg : MullerSchupp.PathGrowth.FinitelyGenerated H.mem) :
    ∃ xs, H=MullerSchupp.CenterCommensurator.subgroupOn xs := by
  obtain ⟨xs,gen⟩ := fg
  refine ⟨xs,?_⟩
  have eq : H.mem = (MullerSchupp.CenterCommensurator.subgroupOn xs).mem :=
    funext fun a => propext ((gen a).trans span_iff)
  cases H
  simp only [MullerSchupp.CenterCommensurator.subgroupOn,Subgroup.mk.injEq] at eq ⊢
  exact eq

def multiply (H K : Subgroup G) (comm : ∀ h, H.mem h → ∀ k, K.mem k → h ⋆ k=k ⋆ h) :
    Hom (Carrier H × Carrier K) G where
  map p := p.1.val ⋆ p.2.val
  unit := GroupLaw.one_mul _
  mult a b := by
    change a.1.val ⋆ b.1.val ⋆ (a.2.val ⋆ b.2.val) = a.1.val ⋆ a.2.val ⋆ (b.1.val ⋆ b.2.val)
    simp only [GroupLaw.assoc]
    rw [← GroupLaw.assoc b.1.val,comm b.1.val b.1.property a.2.val a.2.property,GroupLaw.assoc]

private theorem pull_language {U : Type} (m : Marking ev) (tal : IsHeadLanguage (fun w => read ev w=𝟙))
    (us : List U) (all : ∀ u, u ∈ us) (value : U → G) : IsHeadLanguage (fun w => read value w=𝟙) := by
  let f := fun a => (m.generates (value a)).choose
  have eq (a) : read ev (f a)=value a := (m.generates _).choose_spec
  have word (w : List U) : read ev (w.flatMap f)=read value w := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [MullerSchupp.GrammarDifferences.read,eq,ih]
  obtain ⟨n,h,s,lang⟩ := TreeAdjoiningLanguages.MarkedHeadTransfer.inverse_head tal m.letters m.all us all f
  exact ⟨n,h,s,fun w => (lang w).trans (by dsimp only; rw [word])⟩

theorem one_finite_quotient
    (no : ∀ j, ¬ TreeAdjoiningLanguages.KSObstruction.Decomp (TreeAdjoiningLanguages.KSObstruction.atCut 0) j j (TreeAdjoiningLanguages.KSObstruction.atCut 87))
    (m : Marking ev) (tal : IsHeadLanguage (fun w => read ev w=𝟙)) (H K : Subgroup G)
    (fh : MullerSchupp.PathGrowth.FinitelyGenerated H.mem) (fk : MullerSchupp.PathGrowth.FinitelyGenerated K.mem)
    (comm : ∀ h, H.mem h → ∀ k, K.mem k → h ⋆ k=k ⋆ h) :
    (¬ ∀ xs : List (Cosets (inside H K)), ∃ a, a ∉ xs) ∨
    (¬ ∀ xs : List (Cosets (inside K H)), ∃ a, a ∉ xs) := by
  classical
  obtain ⟨hs,rfl⟩ := generators fh
  obtain ⟨ks,rfl⟩ := generators fk
  let H := MullerSchupp.CenterCommensurator.subgroupOn hs
  let K := MullerSchupp.CenterCommensurator.subgroupOn ks
  let x := TreeAdjoiningLanguages.MarkedHeadTransfer.eval (xs := hs) (𝟙 : Carrier H)
  let y := TreeAdjoiningLanguages.MarkedHeadTransfer.eval (xs := ks) (𝟙 : Carrier K)
  let mx := TreeAdjoiningLanguages.MarkedHeadTransfer.marking hs 𝟙
  let my := TreeAdjoiningLanguages.MarkedHeadTransfer.marking ks 𝟙
  letI : CentralKernel (inside H K) := centralKernel_inside_of_commute comm
  letI : CentralKernel (inside K H) := centralKernel_inside_of_commute (fun k hk h hh => (comm h hh k hk).symm)
  let π := projection (inside H K)
  let ρ := projection (inside K H)
  let μ := multiply H K comm
  let pair := pairLetter x y
  let u := fun a => μ.map (pair a)
  let us := mx.letters.map Sum.inl ++ my.letters.map Sum.inr
  have all (a) : a ∈ us := by cases a <;> simp [us,mx.all,my.all]
  obtain ⟨n,h,s,exact⟩ := pull_language m tal us all u
  have wp : WordProblem u h s := exact
  let good := TreeAdjoiningLanguages.ReducedHead.root_useful wp
  let gr := TreeAdjoiningLanguages.ReducedHead.rules h s
  let root : TreeAdjoiningLanguages.ReducedHead.Node h s := ⟨s,good⟩
  let base := TreeAdjoiningLanguages.ReducedHead.bases good
  let names := TreeAdjoiningLanguages.ReducedHead.vertices (h := h) (start := s) (List.finRange n)
  have namesCover := TreeAdjoiningLanguages.ReducedHead.cover_vertices (h := h) (start := s) (List.finRange n) List.mem_finRange
  have wp' : WordProblem u gr root := TreeAdjoiningLanguages.ReducedHead.preserves_word_problem wp
  have rem (l r) (tree : Head gr root l r) :
      (read pair (l++r)).1.val ⋆ (read pair (l++r)).2.val = 𝟙 := by
    have h := wp'.sound l r tree
    change read (μ.map ∘ pair) (l++r)=𝟙 at h
    rw [← μ.read] at h; exact h
  have sx : RootSound (fun t => (firstProjection π).map (pair t)) gr root := by
    intro l r tree
    change read ((firstProjection π).map ∘ pair) (l++r)=𝟙
    rw [← Hom.read]
    let z := read pair (l++r)
    have e : z.1.val=ι z.2.val := by
      have c := congrArg GroupLaw.inv (MullerSchupp.PathGrowth.inv_unique (rem l r tree))
      simpa only [MullerSchupp.PathGrowth.inv_invol] using c.symm
    apply killed (inside H K) (i := z.1)
    change K.mem z.1.val; rw [e]; exact K.inv z.2.property
  have sy : RootSound (fun t => (secondProjection ρ).map (pair t)) gr root := by
    intro l r tree
    change read ((secondProjection ρ).map ∘ pair) (l++r)=𝟙
    rw [← Hom.read]
    let z := read pair (l++r)
    have e : z.2.val=ι z.1.val := MullerSchupp.PathGrowth.inv_unique (rem l r tree)
    apply killed (inside K H) (i := z.2)
    change H.mem z.2.val; rw [e]; exact H.inv z.1.property
  have complete (w) (unit : read pair w=𝟙) : ∃ l r, Head gr root l r ∧ l++r=w := by
    apply (wp' w).mpr
    change read (μ.map ∘ pair) w=𝟙; rw [← μ.read,unit,μ.unit]
  have res := not_two_infinite no mx my π ρ Quotient.exists_rep Quotient.exists_rep
    base names namesCover sx sy complete
  exact Classical.or_iff_not_imp_left.mpr fun big => fun other => res ⟨Classical.byContradiction big,other⟩

theorem one_vc_of_fg
    (no : ∀ j, ¬ TreeAdjoiningLanguages.KSObstruction.Decomp (TreeAdjoiningLanguages.KSObstruction.atCut 0) j j (TreeAdjoiningLanguages.KSObstruction.atCut 87))
    (center : MullerSchupp.CenterCommensurator.CentralFiniteIndex G) (m : Marking ev)
    (tal : IsHeadLanguage (fun w => read ev w=𝟙)) (H K : Subgroup G)
    (fh : MullerSchupp.PathGrowth.FinitelyGenerated H.mem) (fk : MullerSchupp.PathGrowth.FinitelyGenerated K.mem)
    (comm : ∀ h, H.mem h → ∀ k, K.mem k → h ⋆ k=k ⋆ h) :
    MullerSchupp.CheckedPathLanguages.VirtuallyCyclic H.mem ∨ MullerSchupp.CheckedPathLanguages.VirtuallyCyclic K.mem :=
  (one_finite_quotient no m tal H K fh fk comm).imp (finite_factor_vc center H K fh comm)
    (finite_factor_vc center K H fk (fun k hk h hh => (comm h hh k hk).symm))

end TreeAdjoiningLanguages.CommutingFactorGrid
