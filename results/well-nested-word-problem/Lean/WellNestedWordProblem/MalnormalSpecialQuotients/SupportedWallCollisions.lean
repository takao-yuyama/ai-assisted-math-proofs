import WellNestedWordProblem.MalnormalSpecialQuotients.MinimalWordWallIndices
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedMinimalSteps
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallContactLifting

/-! A shortest word cannot traverse more admissible edges than
there are coarse wall labels when collisions at short range
always identify the same physical wall. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section
variable {L V H : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

theorem length_le_of_supported_wall_collisions [Fintype H]
    (label : ∀ a, DevelopedEdge X o a→H) (accepted : ∀ a, DevelopedEdge X o a→Prop)
    (collide : ∀ (a b : L) (u : DevelopedEdge X o a) (v : DevelopedEdge X o b),
      accepted a u → accepted b v → (metric X o).d u.initial v.initial≤2*(Fintype.card H+1) →
      label a u=label b v → u.physicalWall=v.physicalWall)
    (ir : ∀ a, ¬E a a) (A : Set (sites X o)) (convex : Convex (metric X o) A)
    (x y : sites X o) (hx : x∈A) (hy : y∈A) (w : Word L)
    (read : x.val*eval E w=y.val) (short : Minimal E w)
    (allowed : ∀ (a : L) (s : Bool) (p r : Word L), w=p++(a,s)::r →
      ∀ u : DevelopedEdge X o a, u.initial∈A → u.terminal∈A →
        u.initial.val=origin E a (x.val*eval E p) s → accepted a u) :
    w.length≤Fintype.card H := by
  classical
  let n := Fintype.card H+1
  by_contra! tooLong
  let p := w.take n
  let r := w.drop n
  have cut : p++r=w := List.take_append_drop ..
  have length : p.length=n := by
    dsimp [p]
    rw [List.length_take,Nat.min_eq_left]
    dsimp [n]
    omega
  have minPrefix : Minimal E p := minimal_subword E [] p r (by rw [List.nil_append,cut]; exact short)
  obtain ⟨z,hz,reach,_⟩ := minimal_prefix_in_convex_carrier X o A convex x y hx hy p r
    (cut.symm ▸ read) (cut.symm ▸ short)
  let a (i : Fin p.length) := (p[i.val]'i.isLt).1
  let s (i : Fin p.length) := (p[i.val]'i.isLt).2
  have place (i : Fin p.length) :
      ∃ u : DevelopedEdge X o (a i),
        u.initial.val=origin E (a i) (x.val*eval E (p.take i.val)) (s i) ∧
        accepted (a i) u ∧ (metric X o).d x u.initial≤n := by
    have split : p=p.take i.val++(a i,s i)::p.drop (i.val+1) := by
      calc
        p = p.take i.val ++ p.drop i.val := (List.take_append_drop ..).symm
        _ = _ := by rw [List.drop_eq_getElem_cons i.isLt]
    obtain ⟨u,u₀,u₁,originU,nearU⟩ := developed_edge_of_minimal_step X o A convex x z hx hz p
      reach.symm minPrefix (a i) (s i) (p.take i.val) (p.drop (i.val+1)) split
    have all : w=p.take i.val++(a i,s i)::(p.drop (i.val+1)++r) := by
      calc
        w = p++r := cut.symm
        _ = (p.take i.val++(a i,s i)::p.drop (i.val+1))++r := congrArg (·++r) split
        _ = _ := by rw [List.append_assoc,List.cons_append]
    exact ⟨u,originU,allowed (a i) (s i) (p.take i.val) _ all u u₀ u₁ originU,length ▸ nearU⟩
  choose d origin_ used nearby using place
  have represented (i : Fin p.length) : (d i).physicalWall=wordStepWall E x.val p i :=
    congrArg (Sigma.mk (a i)) (congrArg QuotientGroup.mk (origin_ i))
  let labels (i : Fin p.length) := label (a i) (d i)
  have injective : Function.Injective labels := by
    intro i j same
    have close : (metric X o).d (d i).initial (d j).initial≤2*n := by
      have tri := (metric X o).triangle (d i).initial x (d j).initial
      rw [(metric X o).symm (d i).initial x] at tri
      have l := nearby i
      have r := nearby j
      omega
    have samePhysical := collide (a i) (a j) (d i) (d j) (used i) (used j) close same
    exact minimal_word_step_walls_injective E ir x.val p minPrefix
      ((represented i).symm.trans (samePhysical.trans (represented j)))
  have count := Fintype.card_le_of_injective labels injective
  simp only [Fintype.card_fin,length,n] at count
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.length_le_of_supported_wall_collisions
