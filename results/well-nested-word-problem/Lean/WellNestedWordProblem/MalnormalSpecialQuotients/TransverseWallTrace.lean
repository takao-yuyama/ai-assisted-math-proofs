import WellNestedWordProblem.MalnormalSpecialQuotients.InfiniteEdgeValence

/-! Tree wall traces on the chosen vertex orbit have their
actual edge stabilizers. Reversing the dart gives exactly
the complementary trace. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph MulAction
noncomputable section

variable {G T : Type} [Group G] [MulAction G T] {X : SimpleGraph T}

def translateTreeDart (moves : ∀ g : G,∀ {x y},X.Adj x y → X.Adj (g • x) (g • y))
    (g : G) (d : X.Dart) : X.Dart := ⟨(g • d.fst,g • d.snd),moves g d.adj⟩

variable (moves : ∀ g : G,∀ {x y},X.Adj x y → X.Adj (g • x) (g • y))

private theorem move_reach_after_tree_wall_cut (g : G) (d : X.Dart) {x y : T}
    (reach : (X.deleteEdges {d.edge}).Reachable x y) :
    (X.deleteEdges {(translateTreeDart moves g d).edge}).Reachable (g • x) (g • y) := by
  let F : X.deleteEdges {d.edge} →g X.deleteEdges {(translateTreeDart moves g d).edge} :=
    ⟨fun t=>g • t,fun {a b} h=>by
      obtain ⟨edge,keeps⟩ := deleteEdges_adj.mp h
      refine deleteEdges_adj.mpr ⟨moves g edge,?_⟩
      intro cannot
      apply keeps
      have eq : s(g • a,g • b)=s(g • d.fst,g • d.snd) := Set.mem_singleton_iff.mp cannot
      apply Set.mem_singleton_iff.mpr
      rcases Sym2.eq_iff.mp eq with ⟨l,r⟩|⟨l,r⟩
      · exact Sym2.eq_iff.mpr (.inl ⟨MulAction.injective g l,MulAction.injective g r⟩)
      · exact Sym2.eq_iff.mpr (.inr ⟨MulAction.injective g l,MulAction.injective g r⟩)⟩
  exact ⟨reach.some.map F⟩

theorem transverse_sign_moves (g : G) (d : X.Dart) (x : T) :
    transverseSign (translateTreeDart moves g d) (g • x)=transverseSign d x := by
  classical
  let e := translateTreeDart moves g d
  have back : translateTreeDart moves g⁻¹ e=d := Dart.ext _ _
    (Prod.ext (inv_smul_smul g d.fst) (inv_smul_smul g d.snd))
  have eq : (X.deleteEdges {e.edge}).Reachable e.fst (g • x) ↔ (X.deleteEdges {d.edge}).Reachable d.fst x := by
    constructor
    · intro h
      have reach := move_reach_after_tree_wall_cut moves g⁻¹ e h
      rw [back] at reach
      change (X.deleteEdges {d.edge}).Reachable (g⁻¹ • (g • d.fst)) (g⁻¹ • (g • x)) at reach
      simpa only [inv_smul_smul] using reach
    · exact move_reach_after_tree_wall_cut moves g d
  change decide ((X.deleteEdges {e.edge}).Reachable e.fst (g • x)) =
    decide ((X.deleteEdges {d.edge}).Reachable d.fst x)
  rw [eq]

omit [MulAction G T] [Group G] in
theorem transverse_sign_on_reverse (tree : X.IsTree) (d : X.Dart) (x : T) :
    transverseSign d.symm x=!(transverseSign d x) := by
  obtain ⟨p,simple,_⟩ := tree.connected.exists_path_of_dist d.fst x
  by_cases hit : d.edge∈p.edges
  · have rev : d.symm.edge∈p.edges := d.edge_symm.symm ▸ hit
    have one := transverse_wall_separates_path_ends tree p simple d hit
    have two := transverse_wall_separates_path_ends tree p simple d.symm rev
    rw [(transverse_sign_at_endpoints tree d).1] at one
    have other : transverseSign d.symm d.fst=false := (transverse_sign_at_endpoints tree d.symm).2
    rw [other] at two
    have isFalse : transverseSign d x=false := by cases h : transverseSign d x <;> simp_all
    have isTrue : transverseSign d.symm x=true := by cases h : transverseSign d.symm x <;> simp_all
    rw [isFalse,isTrue]
    rfl
  · have reach : (X.deleteEdges {d.edge}).Reachable d.fst x := ⟨p.toDeleteEdge _ hit⟩
    have one := transverse_sign_reachable d reach
    have two := transverse_sign_reachable d.symm (d.edge_symm.symm ▸ reach)
    rw [(transverse_sign_at_endpoints tree d).1] at one
    have other : transverseSign d.symm d.fst=false := (transverse_sign_at_endpoints tree d.symm).2
    rw [other] at two
    rw [←one,←two]
    rfl

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (Cross edgeGroup)

include moves in
theorem single_edge_transverse_trace_recovers_stabilizer
    (tree : X.IsTree) {u v : T} (edge : X.Adj u v) (oneOrbit : ∀ x y,X.Adj x y → Cross G u v x y)
    (large : Infinite (edgeGroup G u v)) (proper : edgeGroup G u v≠stabilizer G v)
    (apart : ∀ g : G,Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G u v)
    (d : X.Dart) (g : G) :
    (∀ a : G,transverseSign d ((g*a) • u)=transverseSign d (a • u)) ↔ g∈edgeGroup G d.fst d.snd := by
  constructor
  · intro stable
    have injective := WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.single_edge_transverse_signs_on_orbit tree moves edge oneOrbit large proper apart
    have equal : translateTreeDart moves g d=d := by
      apply injective
      funext x
      change transverseSign (translateTreeDart moves g d) x.val=transverseSign d x.val
      obtain ⟨a,read⟩ := x.property
      change a • u=x.val at read
      calc
        _ = transverseSign (translateTreeDart moves g d) (g • ((g⁻¹*a) • u)) := by
          rw [←read,←mul_smul,mul_inv_cancel_left]
        _ = transverseSign d ((g⁻¹*a) • u) := transverse_sign_moves moves g d _
        _ = transverseSign d ((g*(g⁻¹*a)) • u) := (stable (g⁻¹*a)).symm
        _ = _ := by rw [mul_inv_cancel_left,read]
    exact ⟨congrArg (fun q : X.Dart=>q.fst) equal,congrArg (fun q : X.Dart=>q.snd) equal⟩
  · intro member a
    have fixed : translateTreeDart moves g d=d := Dart.ext _ _ (Prod.ext member.1 member.2)
    rw [mul_smul]
    simpa only [fixed] using transverse_sign_moves moves g d (a • u)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.single_edge_transverse_trace_recovers_stabilizer
