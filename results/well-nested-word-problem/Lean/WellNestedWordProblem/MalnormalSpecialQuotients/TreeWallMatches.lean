import WNPlaneRootedTreeAction

/-! Matched walls along a tree have at most one representative
in any vertex space. Each matching is reversible and at most
one wall can continue across any given edge. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph
noncomputable section

variable {V : Type} (X : SimpleGraph V) (W : V→Type)

structure WallMatches where
  related : (Σ v, W v)→(Σ v, W v)→Prop
  edge : ∀ {x y}, related x y → X.Adj x.1 y.1
  symm : ∀ {x y}, related x y → related y x
  atMostOne : ∀ {u v : V} (x : W u) (y z : W v),
    related ⟨u,x⟩ ⟨v,y⟩ → related ⟨u,x⟩ ⟨v,z⟩ → y=z

variable {X W} (F : WallMatches X W)

abbrev WallMatches.connected : (Σ v, W v)→(Σ v, W v)→Prop := Relation.EqvGen F.related

def WallMatches.wallSetoid : Setoid (Σ v, W v) where
  r := F.connected
  iseqv := ⟨fun x => .refl x,fun h => .symm _ _ h,fun h k => .trans _ _ _ h k⟩

abbrev GlobalWall := Quotient F.wallSetoid

abbrev WallMatches.globalWall (v : V) (w : W v) : GlobalWall F := Quotient.mk _ ⟨v,w⟩

variable (t : MullerSchupp.GroupTree.Rooted V)

private def traceToRoot (v : V) (w : W v) : Option (W t.root) := by
  classical
  exact if h : v=t.root then some (h ▸ w) else
    if exists_ : ∃ z : W (t.parent v), F.related ⟨v,w⟩ ⟨t.parent v,z⟩ then
      traceToRoot (t.parent v) exists_.choose
    else none
termination_by t.height v
decreasing_by
  have decr := t.lower v (by assumption)
  omega

private theorem traceToRoot_at_root (w : W t.root) : traceToRoot F t t.root w=some w := by
  rw [traceToRoot,dite_eq_left rfl]

private theorem traceToRoot_step {v : V} (notRoot : v≠t.root) (x : W v) (y : W (t.parent v))
    (joins : F.related ⟨v,x⟩ ⟨t.parent v,y⟩) :
    traceToRoot F t v x=traceToRoot F t (t.parent v) y := by
  have exists_ : ∃ z : W (t.parent v), F.related ⟨v,x⟩ ⟨t.parent v,z⟩ := ⟨y,joins⟩
  rw [traceToRoot,dite_eq_right notRoot,dite_eq_left exists_]
  exact congrArg (traceToRoot F t (t.parent v)) (F.atMostOne x _ _ exists_.choose_spec joins)

private theorem traceToRoot_constant_of_connected
    (isTree : X.IsTree) (o : V) {a b : Σ v, W v} (c : F.connected a b) :
    traceToRoot F (WNPlane.TreeAction.rooted isTree o) a.1 a.2=
      traceToRoot F (WNPlane.TreeAction.rooted isTree o) b.1 b.2 := by
  let t := WNPlane.TreeAction.rooted isTree o
  induction c with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | rel a b match_ =>
    obtain ⟨u,x⟩ := a
    obtain ⟨v,y⟩ := b
    rcases (WNPlane.TreeAction.adjacency isTree o u v).mpr (F.edge match_) with
      ⟨no,eq⟩ | ⟨no,eq⟩
    · change u≠t.root at no
      change t.parent u=v at eq
      subst v
      exact traceToRoot_step F t no x y match_
    · change v≠t.root at no
      change t.parent v=u at eq
      subst u
      exact (traceToRoot_step F t no y x (F.symm match_)).symm

theorem global_wall_injective_at_vertex (tree : X.IsTree) (v : V) :
    Function.Injective (F.globalWall v) := by
  intro x y eq
  have same := traceToRoot_constant_of_connected F tree v (Quotient.exact eq)
  let t := WNPlane.TreeAction.rooted tree v
  have readX : traceToRoot F t v x=some x := traceToRoot_at_root F t (show W t.root from x)
  have readY : traceToRoot F t v y=some y := traceToRoot_at_root F t (show W t.root from y)
  exact Option.some.inj (readX.symm.trans (same.trans readY))

theorem global_wall_of_matching {x y : Σ v, W v} (h : F.related x y) :
    F.globalWall x.1 x.2=F.globalWall y.1 y.2 :=
  Quotient.sound (Relation.EqvGen.rel x y h)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.global_wall_injective_at_vertex
