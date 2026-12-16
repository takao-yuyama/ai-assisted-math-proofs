import HeadCFGGeometry
import HeadVirtuallyCyclic
import VirtuallyCyclicCheckedPaths

/-! From the two structural group properties to a finite ordinary CFG, with
the original head grammar as the only language input. No CFG for a checked
path and no ready-made substitution or coset certificate are parameters. -/

namespace TreeAdjoiningLanguages.HeadCollapse

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.ParentCosets TreeAdjoiningLanguages.CosetAtlas MullerSchupp.HeadSimulation TreeAdjoiningLanguages.HeadFrames MullerSchupp.GrammarDifferences
open MullerSchupp.CheckedPathLanguages MullerSchupp.FiniteCFGAssembly TreeAdjoiningLanguages.HeadVirtuallyCyclic

variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one

def HasFiniteCFG {l : Nat} (L : List (Fin l) → Prop) : Prop :=
  ∃ (a q k : Nat) (rules : List (Symbol (Fin a) (Fin q) (Fin k) ×
    Rhs (Fin l) (Symbol (Fin a) (Fin q) (Fin k)))) (s : Fin a),
    ∀ w, Tree (inList rules) (.inl s) w ↔ L w

theorem cfl_of_finite_cfg {l : Nat} {L : List (Fin l) → Prop} (h : HasFiniteCFG L) : IsContextFree L := by
  classical
  obtain ⟨a,q,k,rs,s,recognized⟩ := h
  let vars := symbols a q k
  have named (v) : ∃ i, vars.get i = v := List.mem_iff_get.mp (mem_symbols v)
  let encode v := Classical.choose (named v)
  have sectionEq v : vars.get (encode v) = v := Classical.choose_spec (named v)
  refine ⟨vars.length, pull (inList rs) vars.get, encode (.inl s), ?_⟩
  intro w
  constructor
  · intro d
    apply (recognized w).mp
    have original := tree_decode d
    simpa only [sectionEq] using original
  · intro hw
    exact tree_encode sectionEq ((recognized w).mpr hw)

theorem finite_cfg_of_named_conditions {letters : Nat} {N : Type}
    (ev : Fin letters → G) (h : HeadRules N (Fin letters)) (start : N)
    (ns : List N) (allNames : ∀ A, A ∈ ns)
    (base : Bases h start) (exactWP : WordProblem ev h start)
    (oneSide : ∀ A, InfiniteSet (H ev base A) → InfiniteSet (K ev base A) →
      VirtuallyCyclic (H ev base A) ∨ VirtuallyCyclic (K ev base A))
    (localVC : ∀ a : G, InfiniteOrder a → LocallyVC (commensurator a)) :
    HasFiniteCFG (fun w => read ev w = 𝟙) := by
  classical
  let kinds : Kinds ev base := fun A => classify ev base A exactWP.sound (fun hBig kBig => by
    rcases oneSide A hBig kBig with hvc | kvc
    · exact Or.inl (rank_of_vc _ hBig hvc)
    · exact Or.inr (rank_of_vc _ kBig kvc))
  let ts := List.finRange letters
  let input := resources ev base kinds ns allNames ts
  let D := TreeAdjoiningLanguages.HeadResources.atoms input
  let mode := fun A => modeOf ev base A (kinds A)
  let pl := TreeAdjoiningLanguages.HeadResources.plan input mode
  let xs := TreeAdjoiningLanguages.FiniteCosetTable.states (TreeAdjoiningLanguages.FiniteCosetTable.endpoints ns mode) D move
  let table := TreeAdjoiningLanguages.FiniteCosetTable.restricted xs D move
  let plan := TreeAdjoiningLanguages.FiniteCosetTable.reindexPlan xs pl
  have facts := frame_facts ev base (lines_of_local_vc localVC) exactWP.sound kinds
    ns allNames ts List.mem_finRange
  have cert : Certificates (evaluation ev) h table plan := TreeAdjoiningLanguages.HeadRuleLayout.finite_certificates facts
  let value : Fin D.length → G := D.get
  have names : Naming (evaluation ev) table value := by
    refine ⟨List.mem_iff_get.mp (TreeAdjoiningLanguages.HeadResources.one_known input), ?_, fun _ m => List.mem_iff_get.mp m⟩
    intro x
    apply List.mem_iff_get.mp
    apply TreeAdjoiningLanguages.HeadResources.terminal_known input
    change ev x ⋆ 𝟙 ∈ 𝟙 :: ts.map ev
    rw [GroupLaw.mul_one]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩)
  have geo := TreeAdjoiningLanguages.HeadCFGGeometry.geometry xs D value (fun a => localVC a.val a.property)
  have encoded := TreeAdjoiningLanguages.VirtuallyCyclicCheckedPaths.direct_finite_cfg geo rfl names cert start
    (root_requested ev base kinds ns allNames ts) (root_result ev base exactWP.sound)
    (fun w good => (exactWP w).mpr good)
  obtain ⟨k,rs,s,ok⟩ := encoded
  exact ⟨D.length, xs.length+1, k, rs, s, ok⟩

theorem finite_cfg_of_two_conditions {letters heads : Nat}
    (ev : Fin letters → G) (h : HeadRules (Fin heads) (Fin letters)) (start : Fin heads)
    (base : Bases h start) (exactWP : WordProblem ev h start)
    (oneSide : ∀ A, InfiniteSet (H ev base A) → InfiniteSet (K ev base A) →
      VirtuallyCyclic (H ev base A) ∨ VirtuallyCyclic (K ev base A))
    (localVC : ∀ a : G, InfiniteOrder a → LocallyVC (commensurator a)) :
    HasFiniteCFG (fun w => read ev w = 𝟙) :=
  finite_cfg_of_named_conditions ev h start (List.finRange heads) List.mem_finRange base exactWP oneSide localVC

theorem cfl_of_two_conditions {letters heads : Nat}
    (ev : Fin letters → G) (h : HeadRules (Fin heads) (Fin letters)) (start : Fin heads)
    (base : Bases h start) (exactWP : WordProblem ev h start)
    (oneSide : ∀ A, InfiniteSet (H ev base A) → InfiniteSet (K ev base A) →
      VirtuallyCyclic (H ev base A) ∨ VirtuallyCyclic (K ev base A))
    (localVC : ∀ a : G, InfiniteOrder a → LocallyVC (commensurator a)) :
    IsContextFree (fun w => read ev w = 𝟙) :=
  cfl_of_finite_cfg (finite_cfg_of_two_conditions ev h start base exactWP oneSide localVC)

end TreeAdjoiningLanguages.HeadCollapse
