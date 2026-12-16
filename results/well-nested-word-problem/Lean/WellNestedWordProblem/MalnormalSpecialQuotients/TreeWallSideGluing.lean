import WellNestedWordProblem.MalnormalSpecialQuotients.TreeWallMatches
import WellNestedWordProblem.MalnormalSpecialQuotients.AdjacentRootParents

/-! Matching local walls along a tree gives side assignments
on the assembled space. Local finiteness of separation
extends across the tree using the shared boundary charts. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph
noncomputable section

variable {V : Type} {X : SimpleGraph V} {W P : V→Type} (F : WallMatches X W)

structure WallSideCharts where
  sign : ∀ v, W v→P v→Bool
  boundary : ∀ u v, P u→P v→Prop
  boundary_symm : ∀ {u v x y}, boundary u v x y → boundary v u y x
  boundary_nonempty : ∀ {u v}, X.Adj u v → ∃ x y, boundary u v x y
  matched : ∀ {u v} {w : W u} {z : W v}, F.related ⟨u,w⟩ ⟨v,z⟩ →
    ∀ {x y}, boundary u v x y → sign u w x=sign v z y
  unmatched : ∀ {u v} {w : W u}, (¬∃ z : W v, F.related ⟨u,w⟩ ⟨v,z⟩) →
    ∀ {x y x' y'}, boundary u v x y → boundary u v x' y' → sign u w x=sign u w x'

variable (B : WallSideCharts (P:=P) F)

private def readState (v : V) (s : W v⊕Bool) (x : P v) : Bool :=
  s.elim (fun wall => B.sign v wall x) id

private def forwardState {u v : V} (e : X.Adj u v) (s : W u⊕Bool) : W v⊕Bool := by
  classical
  exact s.elim (fun w =>
    if h : ∃ z : W v, F.related ⟨u,w⟩ ⟨v,z⟩ then .inl h.choose
    else .inr (B.sign u w (B.boundary_nonempty e).choose)) Sum.inr

private theorem state_forward_agrees {u v : V} (e : X.Adj u v) (s : W u⊕Bool) {x y}
    (port : B.boundary u v x y) :
    readState F B u s x=readState F B v (forwardState F B e s) y := by
  classical
  cases s with
  | inr d => rfl
  | inl w =>
    unfold forwardState
    change B.sign u w x=readState F B v (if h : ∃ z : W v, F.related ⟨u,w⟩ ⟨v,z⟩ then .inl h.choose
      else .inr (B.sign u w (B.boundary_nonempty e).choose)) y
    split
    · rename_i exists_
      exact B.matched exists_.choose_spec port
    · rename_i absent
      exact B.unmatched absent port (B.boundary_nonempty e).choose_spec.choose_spec

private theorem forward_wall_has_same_class {u v : V} (e : X.Adj u v) (s : W u⊕Bool) (z : W v)
    (read : forwardState F B e s=.inl z) :
    ∃ w : W u, s=.inl w ∧ (F.globalWall u w=F.globalWall v z) := by
  classical
  cases s with
  | inr d => cases read
  | inl w =>
    unfold forwardState at read
    change (if h : ∃ z : W v,F.related ⟨u,w⟩ ⟨v,z⟩ then Sum.inl h.choose
      else Sum.inr (B.sign u w (B.boundary_nonempty e).choose))=Sum.inl z at read
    split at read
    · rename_i h
      obtain rfl := Sum.inl.inj read
      exact ⟨w,rfl,global_wall_of_matching F h.choose_spec⟩
    · cases read

private theorem forward_from_match {u v : V} (e : X.Adj u v) {w : W u} {z : W v}
    (joins : F.related ⟨u,w⟩ ⟨v,z⟩) : forwardState F B e (.inl w)=.inl z := by
  classical
  have exists_ : ∃ q : W v, F.related ⟨u,w⟩ ⟨v,q⟩ := ⟨z,joins⟩
  unfold forwardState
  change (if h : ∃ q : W v, F.related ⟨u,w⟩ ⟨v,q⟩ then Sum.inl h.choose
    else Sum.inr (B.sign u w (B.boundary_nonempty e).choose))=Sum.inl z
  rw [dite_eq_left exists_]
  exact congrArg Sum.inl (F.atMostOne w _ _ exists_.choose_spec joins)

variable (tree : X.IsTree) (o : V) (w : W o)

private theorem byParentEdge (v : V) (h : v≠o) :
    X.Adj ((WNPlane.TreeAction.rooted tree o).parent v) v :=
  (WNPlane.TreeAction.parent_spec tree o v h).1.symm

private def propagatedState (v : V) : W v⊕Bool := by
  classical
  exact if h : v=o then .inl (h.symm ▸ w) else
    forwardState F B (byParentEdge tree o v h) (propagatedState ((WNPlane.TreeAction.rooted tree o).parent v))
termination_by X.dist o v
decreasing_by
  have d := (WNPlane.TreeAction.parent_spec tree o v (by assumption)).2
  exact Nat.lt_of_succ_le d.le

private theorem propagated_state_source (v : V) (z : W v) :
    propagatedState F B tree o w v=.inl z → F.globalWall o w=F.globalWall v z := by
  intro read
  induction level : X.dist o v using Nat.strong_induction_on generalizing v with
  | h n earlier =>
    classical
    by_cases base : v=o
    · subst v
      rw [propagatedState,dite_eq_left rfl] at read
      exact congrArg (F.globalWall o) (Sum.inl.inj read : w=z)
    · rw [propagatedState,dite_eq_right base] at read
      obtain ⟨u,up,after⟩ := forward_wall_has_same_class F B _ _ z read
      have drop := (WNPlane.TreeAction.parent_spec tree o v base).2
      have low : X.dist o ((WNPlane.TreeAction.rooted tree o).parent v)<n := Nat.lt_of_succ_le (drop.trans level).le
      exact (earlier _ low _ u up rfl).trans after

private theorem propagation_agrees_across_boundary {u v : V} (e : X.Adj u v) {x y}
    (joins : B.boundary u v x y) :
    readState F B u (propagatedState F B tree o w u) x=
      readState F B v (propagatedState F B tree o w v) y := by
  let t := WNPlane.TreeAction.rooted tree o
  rcases (WNPlane.TreeAction.adjacency tree o u v).mpr e with ⟨no,eq⟩ | ⟨no,eq⟩
  · change t.parent u=v at eq
    subst v
    change u≠o at no
    rw [show propagatedState F B tree o w u=
      forwardState F B (byParentEdge tree o u no) (propagatedState F B tree o w (t.parent u)) from by
        rw [propagatedState,dite_eq_right no]]
    exact (state_forward_agrees F B (byParentEdge tree o u no) _ (B.boundary_symm joins)).symm
  · change t.parent v=u at eq
    subst u
    change v≠o at no
    rw [show propagatedState F B tree o w v=
      forwardState F B (byParentEdge tree o v no) (propagatedState F B tree o w (t.parent v)) from by
        rw [propagatedState,dite_eq_right no]]
    exact state_forward_agrees F B (byParentEdge tree o v no) _ joins

private theorem propagated_state_at_root :
    propagatedState F B tree o w o=.inl w := by rw [propagatedState,dite_eq_left rfl]

private theorem propagated_state_at_matched_neighbour {v : V} (z : W v)
    (joins : F.related ⟨o,w⟩ ⟨v,z⟩) : propagatedState F B tree o w v=.inl z := by
  classical
  have e := F.edge joins
  have ne : v≠o := fun h => e.ne h.symm
  rw [propagatedState,dite_eq_right ne]
  have parents : (WNPlane.TreeAction.rooted tree o).parent v=o :=
    WNPlane.TreeAction.parent_for_adjacent_root tree e
  have forward (u : V) (h : u=o) (ed : X.Adj u v) :
      forwardState F B ed (propagatedState F B tree o w u)=.inl z := by
    subst u
    rw [propagated_state_at_root]
    exact forward_from_match F B ed joins
  exact forward _ parents _

private theorem forward_state_of_parent_coincidence {u v x : V} (eq : u=v)
    (e : X.Adj u x) (e' : X.Adj v x) (p : W u⊕Bool) (q : W v⊕Bool) (read : (eq ▸ p)=q) :
    forwardState F B e p=forwardState F B e' q := by
  subst v
  obtain rfl : p=q := read
  rfl

private theorem propagated_state_across_matched_root {v : V} (z : W v)
    (joins : F.related ⟨o,w⟩ ⟨v,z⟩) (x : V) :
    propagatedState F B tree o w x=propagatedState F B tree v z x := by
  induction level : X.dist o x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    classical
    by_cases a : x=o
    · subst x
      exact (propagated_state_at_root F B tree o w).trans
        (propagated_state_at_matched_neighbour F B tree v z w (F.symm joins)).symm
    by_cases b : x=v
    · subst x
      exact (propagated_state_at_matched_neighbour F B tree o w z joins).trans
        (propagated_state_at_root F B tree v z).symm
    let p := (WNPlane.TreeAction.rooted tree o).parent x
    let q := (WNPlane.TreeAction.rooted tree v).parent x
    have eq : p=q := WNPlane.TreeAction.parent_away_from_adjacent_roots tree (F.edge joins) a b
    have lower : X.dist o p+1=X.dist o x := (WNPlane.TreeAction.parent_spec tree o x a).2
    have low : X.dist o p<n := by omega
    have previous := ih (X.dist o p) low p rfl
    have track (k l : V) (s : k=l) :
        (s ▸ propagatedState F B tree v z k)=propagatedState F B tree v z l := by subst l; rfl
    have ready : (eq ▸ propagatedState F B tree o w p)=propagatedState F B tree v z q := by
      exact (congrArg (fun s : W p⊕Bool => (eq ▸ s : W q⊕Bool)) previous).trans (track p q eq)
    have one : propagatedState F B tree o w x=
        forwardState F B (byParentEdge tree o x a) (propagatedState F B tree o w p) := by
      rw [propagatedState,dite_eq_right a]
    have two : propagatedState F B tree v z x=
        forwardState F B (byParentEdge tree v x b) (propagatedState F B tree v z q) := by
      rw [propagatedState,dite_eq_right b]
    exact one.trans ((forward_state_of_parent_coincidence F B eq _ _ _ _ ready).trans two.symm)

private theorem propagated_state_independent_of_representative {a b : Σ v, W v}
    (eq : F.connected a b) (x : V) :
    propagatedState F B tree a.1 a.2 x=propagatedState F B tree b.1 b.2 x := by
  induction eq with
  | refl => rfl
  | rel a b h => exact propagated_state_across_matched_root F B tree a.1 a.2 b.2 h x
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

def gluedSide (c : GlobalWall F) (x : Σ v, P v) : Bool :=
  let a := c.out
  readState F B x.1 (propagatedState F B tree a.1 a.2 x.1) x.2

theorem glued_side_of_local_wall (u : V) (z : W u) (x : P u) :
    gluedSide F B tree (F.globalWall u z) ⟨u,x⟩=B.sign u z x := by
  let c := F.globalWall u z
  have eq : F.connected c.out ⟨u,z⟩ := Quotient.exact c.out_eq
  change readState F B u (propagatedState F B tree c.out.1 c.out.2 u) x=B.sign u z x
  rw [propagated_state_independent_of_representative F B tree eq u,propagated_state_at_root]
  rfl

theorem glued_side_agrees_on_boundary (c : GlobalWall F) {u v : V} (e : X.Adj u v) {x y}
    (port : B.boundary u v x y) : gluedSide F B tree c ⟨u,x⟩=gluedSide F B tree c ⟨v,y⟩ :=
  propagation_agrees_across_boundary F B tree c.out.1 c.out.2 e port

theorem separating_glued_walls_finite
    (site : ∀ v (x y : P v), {w : W v | B.sign v w x≠B.sign v w y}.Finite)
    (x y : Σ v, P v) :
    {c : GlobalWall F | gluedSide F B tree c x≠gluedSide F B tree c y}.Finite := by
  let apart (x y : Σ v, P v) := {c : GlobalWall F | gluedSide F B tree c x≠gluedSide F B tree c y}
  have native (v : V) (a b : P v) : (apart ⟨v,a⟩ ⟨v,b⟩).Finite := by
    apply ((site v a b).image (F.globalWall v)).subset
    intro c apart_
    let r := c.out
    cases reading : propagatedState F B tree r.1 r.2 v with
    | inr val =>
      change readState F B v (propagatedState F B tree r.1 r.2 v) a≠
        readState F B v (propagatedState F B tree r.1 r.2 v) b at apart_
      rw [reading] at apart_
      exact (apart_ rfl).elim
    | inl w =>
      have eq := propagated_state_source F B tree r.1 r.2 v w reading
      have whole : F.globalWall r.1 r.2=c := c.out_eq
      refine ⟨w,?_,eq.symm.trans whole⟩
      change readState F B v (propagatedState F B tree r.1 r.2 v) a≠
        readState F B v (propagatedState F B tree r.1 r.2 v) b at apart_
      rw [reading] at apart_
      exact apart_
  have follows {u v : V} (p : X.Walk u v) (a : P u) (b : P v) :
      (apart ⟨u,a⟩ ⟨v,b⟩).Finite := by
    induction p with
    | nil => exact native _ a b
    | @cons u v w e _ ih =>
      obtain ⟨x₀,y₀,port⟩ := B.boundary_nonempty e
      apply ((native u a x₀).union (ih y₀ b)).subset
      intro c crosses_
      have bridge := glued_side_agrees_on_boundary F B tree c e port
      by_cases before : gluedSide F B tree c ⟨u,a⟩=gluedSide F B tree c ⟨u,x₀⟩
      · exact Or.inr (fun same => crosses_ (before.trans (bridge.trans same)))
      · exact Or.inl before
  obtain ⟨p⟩ := tree.connected x.1 y.1
  exact follows p x.2 y.2

/-- An isomorphism of the tree together with its wall and boundary charts. -/
structure WallChartTransport where
  treeMap : X≃g X
  wallMap : ∀ v, W v≃W (treeMap v)
  siteMap : ∀ v, P v≃P (treeMap v)
  correspondence : ∀ {u v} (w : W u) (z : W v),
    F.related ⟨treeMap u,wallMap u w⟩ ⟨treeMap v,wallMap v z⟩ ↔ F.related ⟨u,w⟩ ⟨v,z⟩
  boundaries : ∀ {u v} (x : P u) (y : P v),
    B.boundary (treeMap u) (treeMap v) (siteMap u x) (siteMap v y) ↔ B.boundary u v x y
  signs : ∀ u w x, B.sign (treeMap u) (wallMap u w) (siteMap u x)=B.sign u w x

variable (f : WallChartTransport F B)

def wallChartMap (u : Σ v, W v) : Σ v, W v := ⟨f.treeMap u.1,f.wallMap u.1 u.2⟩

def siteChartMap (u : Σ v, P v) : Σ v, P v := ⟨f.treeMap u.1,f.siteMap u.1 u.2⟩

private theorem wall_chart_preserves_matches {x y : Σ v, W v}
    (h : F.connected x y) : F.connected (wallChartMap F B f x) (wallChartMap F B f y) := by
  induction h with
  | refl => exact .refl _
  | rel x y cert => exact .rel _ _ ((f.correspondence x.2 y.2).mpr cert)
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

def globalWallChartMap : GlobalWall F→GlobalWall F :=
  Quotient.lift (fun v => F.globalWall (f.treeMap v.1) (f.wallMap v.1 v.2))
    (fun _ _ h => Quotient.sound (wall_chart_preserves_matches F B f h))

private def transportState (u : V) : W u⊕Bool→W (f.treeMap u)⊕Bool :=
  Sum.map (f.wallMap u) id

private theorem transported_state_read (u : V) (a : W u⊕Bool) (x : P u) :
    readState F B (f.treeMap u) (transportState F B f u a) (f.siteMap u x)=readState F B u a x := by
  cases a with
  | inr c => rfl
  | inl w => exact f.signs u w x

private theorem forward_state_of_transported_chart {u v : V} (e : X.Adj u v) (a : W u⊕Bool) :
    transportState F B f v (forwardState F B e a)=
      forwardState F B (f.treeMap.toHom.map_adj e) (transportState F B f u a) := by
  classical
  let e' := f.treeMap.toHom.map_adj e
  cases a with
  | inr c => rfl
  | inl w =>
    by_cases present : ∃ z : W v, F.related ⟨u,w⟩ ⟨v,z⟩
    · obtain ⟨z,joins⟩ := present
      have transformed := (f.correspondence w z).mpr joins
      rw [forward_from_match F B e joins]
      change Sum.inl (f.wallMap v z)=forwardState F B e' (.inl (f.wallMap u w))
      rw [forward_from_match F B e' transformed]
    · have missing : ¬∃ z : W (f.treeMap v), F.related ⟨f.treeMap u,f.wallMap u w⟩ ⟨f.treeMap v,z⟩ := by
        rintro ⟨z,joins⟩
        obtain ⟨z,rfl⟩ := (f.wallMap v).surjective z
        exact present ⟨z,(f.correspondence w z).mp joins⟩
      let p := B.boundary_nonempty e
      let q := B.boundary_nonempty e'
      let x := p.choose
      let y := p.choose_spec.choose
      have first := (f.boundaries x y).mpr p.choose_spec.choose_spec
      have next := q.choose_spec.choose_spec
      have eq := (f.signs u w x).symm.trans (B.unmatched missing first next)
      have left : forwardState F B e (.inl w)=.inr (B.sign u w x) := by
        unfold forwardState
        change (if h : ∃ z : W v, F.related ⟨u,w⟩ ⟨v,z⟩ then Sum.inl h.choose
          else Sum.inr (B.sign u w x))=.inr (B.sign u w x)
        rw [dite_eq_right present]
      have right : forwardState F B e' (.inl (f.wallMap u w))=
          .inr (B.sign (f.treeMap u) (f.wallMap u w) q.choose) := by
        unfold forwardState
        change (if h : ∃ z : W (f.treeMap v), F.related ⟨f.treeMap u,f.wallMap u w⟩ ⟨f.treeMap v,z⟩ then
          Sum.inl h.choose else Sum.inr (B.sign (f.treeMap u) (f.wallMap u w) q.choose))=_
        rw [dite_eq_right missing]
      rw [left,show transportState F B f u (.inl w)=.inl (f.wallMap u w) from rfl,right]
      exact congrArg Sum.inr eq

private theorem propagated_state_under_chart (v : V) :
    transportState F B f v (propagatedState F B tree o w v)=
      propagatedState F B tree (f.treeMap o) (f.wallMap o w) (f.treeMap v) := by
  induction level : X.dist o v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    classical
    by_cases base : v=o
    · subst v
      rw [propagated_state_at_root,propagated_state_at_root]
      rfl
    have other : f.treeMap v≠f.treeMap o := fun eq => base (f.treeMap.injective eq)
    let p := (WNPlane.TreeAction.rooted tree o).parent v
    let q := (WNPlane.TreeAction.rooted tree (f.treeMap o)).parent (f.treeMap v)
    have parentEq : f.treeMap p=q := WNPlane.TreeAction.parent_commutes_with_graph_iso tree f.treeMap base
    have decrease : X.dist o p+1=X.dist o v := (WNPlane.TreeAction.parent_spec tree o v base).2
    have low : X.dist o p<n := by omega
    have before := ih (X.dist o p) low p rfl
    have chart_step (x y : V) (h : x=y) :
        (h ▸ propagatedState F B tree (f.treeMap o) (f.wallMap o w) x)=
          propagatedState F B tree (f.treeMap o) (f.wallMap o w) y := by
      subst y
      rfl
    have ready : (parentEq ▸ transportState F B f p (propagatedState F B tree o w p))=
        propagatedState F B tree (f.treeMap o) (f.wallMap o w) q :=
      (congrArg (fun s : W (f.treeMap p)⊕Bool => (parentEq ▸ s : W q⊕Bool)) before).trans
        (chart_step _ _ parentEq)
    have compute : propagatedState F B tree o w v=
        forwardState F B (byParentEdge tree o v base) (propagatedState F B tree o w p) := by
      rw [propagatedState,dite_eq_right base]
    have rest : propagatedState F B tree (f.treeMap o) (f.wallMap o w) (f.treeMap v)=
        forwardState F B (byParentEdge tree (f.treeMap o) (f.treeMap v) other)
          (propagatedState F B tree (f.treeMap o) (f.wallMap o w) q) := by
      rw [propagatedState,dite_eq_right other]
    rw [compute,forward_state_of_transported_chart,rest]
    exact forward_state_of_parent_coincidence F B parentEq _ _ _ _ ready

theorem glued_side_respects_chart (c : GlobalWall F) (x : Σ v, P v) :
    gluedSide F B tree (globalWallChartMap F B f c) (siteChartMap F B f x)=gluedSide F B tree c x := by
  let a := c.out
  let d := globalWallChartMap F B f c
  have wc : F.globalWall a.1 a.2=c := c.out_eq
  have rule : F.globalWall (f.treeMap a.1) (f.wallMap a.1 a.2)=d :=
    congrArg (globalWallChartMap F B f) wc
  have r : F.connected d.out ⟨f.treeMap a.1,f.wallMap a.1 a.2⟩ :=
    Quotient.exact (d.out_eq.trans rule.symm)
  change readState F B (f.treeMap x.1) (propagatedState F B tree d.out.1 d.out.2 (f.treeMap x.1)) (f.siteMap x.1 x.2)=_
  rw [propagated_state_independent_of_representative F B tree r (f.treeMap x.1),
    ←propagated_state_under_chart F B tree a.1 a.2 f]
  exact transported_state_read F B f x.1 _ x.2

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.glued_side_agrees_on_boundary
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.separating_glued_walls_finite

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.glued_side_of_local_wall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.glued_side_respects_chart
