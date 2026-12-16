import WNPlaneForest
import Mathlib.Data.Fintype.EquivFin

/-! Relabel a finite traversal by its actual node and leaf types. Every tag
occurs once, so transferring the sparse support preserves its cardinality. -/
namespace WNPlane.Forest
open GridConjugation ForestGrid WellNestedMCFG
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {I L J A G T : Type} [Group G]

def rename (f : I→J) (g : L→A) : Token I L→Token J A
  | .enter i => .enter (f i)
  | .exit i => .exit (f i)
  | .leaf j => .leaf (g j)

def tokenEquiv (f : I≃J) (g : L≃A) : Token I L≃Token J A where
  toFun := rename f g
  invFun := rename f.symm g.symm
  left_inv t := by cases t <;> simp [rename]
  right_inv t := by cases t <;> simp [rename]

theorem value_rename (a : J→G) (b : A→G) (u : J→ℕ) (e : A→ℕ) (f : I→J) (g : L→A)
    (w : List (Token I L)) : GridConjugation.value a b u e (w.map (rename f g)) =
      GridConjugation.value (a∘f) (b∘g) (u∘f) (e∘g) w := by
  unfold GridConjugation.value
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t _; cases t <;> rfl

theorem canonical_letters [DecidableEq (Token I L)] (w : List (Token I L)) (nd : w.Nodup) (all : ∀p,p∈w) :
    letters (nd.getEquivOfForallMemList w all)=w := by
  classical
  unfold letters
  rw [←List.ofFn_eq_map]
  exact List.ofFn_getElem

theorem sparse_traversal {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1}) :
    ∃ K : ℕ,∀(I L : Type) [Fintype I] [Fintype L] (_leaf:L)
      (a : I→G) (b : L→G) (w : List (Token I L)), w.Nodup → (∀t,t∈w) →
      (∀u N,GridConjugation.value a b u (fun _ => N) w=1) → ∀threshold : ℕ,
      ∃ N>threshold,∃u:I→ℕ,∃e:L→ℕ,(∃j,0<e j) ∧
        (Finset.univ.filter (fun j => 0<e j)).card≤2*K ∧
        (∀s:ℕ,GridConjugation.value a b u (fun j => N+s*e j) w=1) ∧
        ∀i:I,∃v:I→ℕ,u i≠v i ∧ (∀j,j≠i→u j=v j) ∧
          ∀s:ℕ,GridConjugation.value a b v (fun j => N+s*e j) w=1 := by
  classical
  obtain ⟨K,H⟩ := sparse_forest m wp
  refine ⟨K,?_⟩
  intro I L _ _ leaf a b w nd all unit threshold
  let fi := Fintype.equivFin I
  let fl := Fintype.equivFin L
  let first := nd.getEquivOfForallMemList w all
  let order := first.trans (tokenEquiv fi fl)
  have eqw : letters order=w.map (rename fi fl) := by
    calc letters order = (letters first).map (rename fi fl) := by
           unfold letters; rw [List.map_map]; rfl
         _ = _ := congrArg (List.map (rename fi fl)) (canonical_letters w nd all)
  have eval (u : Fin (Fintype.card I)→ℕ) (e : Fin (Fintype.card L)→ℕ) :
      GridConjugation.value (a∘fi.symm) (b∘fl.symm) u e (letters order) =
      GridConjugation.value a b (u∘fi) (e∘fl) w := by
    rw [eqw,value_rename]
    simp [Function.comp_def]
  obtain ⟨N,above,u,e,nz,cap,eq,others⟩ := H order (a∘fi.symm) (b∘fl.symm) (fl leaf)
    (fun z n => (eval z (fun _ => n)).trans (unit _ _)) threshold
  refine ⟨N,above,u∘fi,e∘fl,?_,?_,fun s => (eval u (fun j => N+s*e j)).symm.trans (eq s),?_⟩
  · obtain ⟨j,hj⟩ := nz; exact ⟨fl.symm j,by simpa using hj⟩
  · refine (Finset.card_le_card_of_injOn fl ?_ fl.injective.injOn).trans cap
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
  · intro i
    obtain ⟨v,at_,off,pump⟩ := others (fi i)
    exact ⟨v∘fi,at_,fun j hj => off _ (fun eq => hj (fi.injective eq)),fun s =>
      (eval v (fun j => N+s*e j)).symm.trans (pump s)⟩

#print axioms sparse_traversal
end WNPlane.Forest
