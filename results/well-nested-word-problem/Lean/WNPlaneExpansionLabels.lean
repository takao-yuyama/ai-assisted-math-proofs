import WNPlanePerfectShape
import WNPlaneForestObstruction

/-! Group labels determined by the successive child choices of a finite tree. -/
namespace WNPlane.Forest
variable {I L J A Z G : Type}

theorem root_relabel (f : I→J) (g : L→A) (a : J→G) (b : A→G) (t : Tree I L) :
    root a b (relabel f g t)=root (a ∘ f) (b ∘ g) t := by cases t <;> rfl

inductive Valid (a : I→G) (b : L→G) (Q : G→List G→Prop) : Tree I L→Prop
  | leaf (j : L) : Valid a b Q (.leaf j)
  | node {i cs} (localRule : Q (a i) (cs.map (root a b)))
      (children : ∀c∈cs,Valid a b Q c) : Valid a b Q (.node i cs)

theorem valid_relabel (f : I→J) (g : L→A) (a : J→G) (b : A→G) (Q : G→List G→Prop)
    (t : Tree I L) (v : Valid (a ∘ f) (b ∘ g) Q t) : Valid a b Q (relabel f g t) := by
  induction t using tree_cases with
  | leaf => exact .leaf _
  | node i cs ih =>
    cases v with
    | node h child =>
      apply Valid.node
      · simpa only [relabeled_map,List.map_map,Function.comp_def,root_relabel] using h
      · intro c hc
        rw [relabeled_map] at hc
        obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        exact ih _ hd (child _ hd)

theorem Valid.at_occurrence {a : I→G} {b : L→G} {Q : G→List G→Prop} {ts : List (Tree I L)}
    (roots : ∀t∈ts,Valid a b Q t) {t : Tree I L} (sub : Occurs ts t) : Valid a b Q t := by
  induction sub with
  | root h => exact roots _ h
  | child _ h ih => cases ih with | node _ child => exact child _ h

variable {k : ℕ}
def nodeState (step : Z→Fin k→Z) (z : Z) : (d : ℕ)→Nodes k d→Z
  | 0, i => i.elim
  | _+1, none => z
  | d+1, some (j,i) => nodeState step (step z j) d i

def leafState (step : Z→Fin k→Z) (z : Z) : (d : ℕ)→Tips k d→Z
  | 0, _ => z
  | d+1, (j,i) => leafState step (step z j) d i

theorem root_perfect (step : Z→Fin k→Z) (z : Z) (f : Z→G) (d : ℕ) :
    root (f ∘ nodeState step z d) (f ∘ leafState step z d) (perfect k d)=f z := by cases d <;> rfl

theorem valid_perfect (step : Z→Fin k→Z) (f : Z→G) (Q : G→List G→Prop)
    (rules : ∀z,Q (f z) ((List.finRange k).map (fun j => f (step z j))))
    (z : Z) (d : ℕ) : Valid (f ∘ nodeState step z d) (f ∘ leafState step z d) Q (perfect k d) := by
  induction d generalizing z with
  | zero => exact .leaf _
  | succ d ih =>
    let a := f ∘ nodeState step z (d+1)
    let b := f ∘ leafState step z (d+1)
    change Valid a b Q (.node none ((blockForest k (perfect k d)).map (relabel some id)))
    apply Valid.node
    · have same (j : Fin k) :
          root a b (relabel some id (relabel (Prod.mk j) (Prod.mk j) (perfect k d)))=f (step z j) := by
        rw [root_relabel,root_relabel]
        exact root_perfect step (step z j) f d
      rw [show a none=f z from rfl]
      simpa only [blockForest,List.map_map,Function.comp_def,same] using rules z
    · intro c hc
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      apply valid_relabel
      apply valid_relabel
      exact ih (step z j)

theorem many_leaves (r k d : ℕ) (i : Fin r) :
    k^d ≤ (leaves (relabel (Prod.mk i) (Prod.mk i) (perfect k d))).length := by
  classical
  let c := relabel (Prod.mk i) (Prod.mk i) (perfect k d)
  let Y := (leaves c).toFinset
  let f (j : Tips k d) : Y := ⟨(i,j),List.mem_toFinset.mpr (by
    apply List.mem_filterMap.mpr
    refine ⟨.leaf (i,j),?_,rfl⟩
    rw [show c=relabel (Prod.mk i) (Prod.mk i) (perfect k d) from rfl,tokens_relabel]
    exact List.mem_map.mpr ⟨.leaf j,traversal_all _ _ _,rfl⟩)⟩
  have inj : Function.Injective f := fun _ _ e => congrArg (fun v : Y => v.val.2) e
  have size := Nat.card_le_card_of_injective f inj
  rw [tips_card,Nat.card_eq_fintype_card,Fintype.card_coe] at size
  exact size.trans (List.toFinset_card_le _)

def sampleTip {k : ℕ} (i : Fin k) : (d : ℕ)→Tips k d
  | 0 => ()
  | d+1 => (i,sampleTip i d)

#print axioms valid_perfect
end WNPlane.Forest
