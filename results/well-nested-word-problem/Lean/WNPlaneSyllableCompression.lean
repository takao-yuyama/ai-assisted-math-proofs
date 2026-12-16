import WNPlaneSyllableTree

/-! A uniform linear bound and simultaneous pumping for any binary
parse presentation whose annotated rules respect the interval layouts. -/
namespace WNPlane.SyllableTree
open TreeAdjoiningLanguages.HeadFiniteFibers WellNestedWordProblem.ParikhTrees SyllableSpans
variable {N M : Type} [DecidableEq N] [AddCommMonoid M]

theorem binary_compression (names : List N) (all : ∀n,n∈names) (k : ℕ) :
    ∃C:ℕ,∀(R : Rules (Ann N)) (f : Ann N→M)
      (_local : ∀ t,Valid R t→Local k t) (t : TreeAdjoiningLanguages.HeadFiniteFibers.Tree (Ann N)) (_ok : Valid R t),
      ∃ s, Valid R s ∧ tag s=tag t ∧ nodes s≤C*(width t+1) ∧
        ∃ v:M,treeWeight f t=treeWeight f s+v ∧
          ∀n:ℕ,∃u, Valid R u ∧ tag u=tag t ∧ treeWeight f u=treeWeight f t+n • v := by
  obtain ⟨C,total⟩ := linear_bound names all k
  refine ⟨C,fun R f local_ t ok => ?_⟩
  obtain ⟨s,sv,st,simple,v,eq,pump⟩ := SyllablePruning.compress R f t ok
  have lim := total s (local_ s sv) simple
  have same : width s=width t := congrArg (fun a : Ann N => amount weight a.2) st
  exact ⟨s,sv,st,same ▸ lim,v,eq,pump⟩

#print axioms binary_compression
end WNPlane.SyllableTree
