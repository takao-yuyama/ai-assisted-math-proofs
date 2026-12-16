import WellNestedWordProblem.CubicalGeometry.TransverseTreeWalls

/-! Transverse walls remain distinct after restricting their
sides to one marked vertex orbit. A marked point is available
in every component left after deleting any two tree edges. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph
noncomputable section

variable {T : Type} {X : SimpleGraph T}

theorem transverse_sign_reachable (d : X.Dart) {x y : T}
    (r : (X.deleteEdges {d.edge}).Reachable x y) : transverseSign d x=transverseSign d y := by
  classical
  have iff : (X.deleteEdges {d.edge}).Reachable d.fst x ↔ (X.deleteEdges {d.edge}).Reachable d.fst y :=
    ⟨fun h=>h.trans r,fun h=>h.trans r.symm⟩
  unfold transverseSign
  rw [iff]

theorem transverse_sign_at_endpoints (tree : X.IsTree) (d : X.Dart) :
    transverseSign d d.fst=true ∧ transverseSign d d.snd=false := by
  classical
  have bridge : X.IsBridge d.edge := (isAcyclic_iff_forall_isBridge.mp tree.isAcyclic) d.edge_mem
  have no : ¬(X.deleteEdges {d.edge}).Reachable d.fst d.snd := isBridge_iff.mp bridge
  refine ⟨by simp [transverseSign],?_⟩
  change decide ((X.deleteEdges {d.edge}).Reachable d.fst d.snd)=false
  exact decide_eq_false no

private theorem reach_after_deleting_pair {x y : T} (d e : X.Dart)
    (r : (X.deleteEdges {d.edge,e.edge}).Reachable x y) :
    (X.deleteEdges {d.edge}).Reachable x y ∧ (X.deleteEdges {e.edge}).Reachable x y := by
  let intoD : (X.deleteEdges {d.edge,e.edge}) →g (X.deleteEdges {d.edge}) :=
    ⟨id,fun h=>by
      obtain ⟨edge,keeps⟩ := deleteEdges_adj.mp h
      refine deleteEdges_adj.mpr ⟨edge,?_⟩
      intro bad
      exact keeps (Or.inl (Set.mem_singleton_iff.mp bad))⟩
  let intoE : (X.deleteEdges {d.edge,e.edge}) →g (X.deleteEdges {e.edge}) :=
    ⟨id,fun h=>by
      obtain ⟨edge,keeps⟩ := deleteEdges_adj.mp h
      refine deleteEdges_adj.mpr ⟨edge,?_⟩
      intro bad
      exact keeps (Or.inr bad)⟩
  exact ⟨⟨r.some.map intoD⟩,⟨r.some.map intoE⟩⟩

theorem transverse_sign_injective_on_marked_vertices (tree : X.IsTree) (M : Set T)
    (cover : ∀ (d e : X.Dart) x,∃ m∈M,(X.deleteEdges {d.edge,e.edge}).Reachable x m) :
    Function.Injective (fun d : X.Dart=>fun x : M=>transverseSign d x.val) := by
  intro d e equal
  have globally (x : T) : transverseSign d x=transverseSign e x := by
    obtain ⟨m,marked,r⟩ := cover d e x
    have ⟨left,right⟩ := reach_after_deleting_pair d e r
    exact (transverse_sign_reachable d left).trans
      ((congrFun equal ⟨m,marked⟩).trans (transverse_sign_reachable e right).symm)
  have dEnds := transverse_sign_at_endpoints tree d
  have eEnds := transverse_sign_at_endpoints tree e
  have same : d.edge=e.edge := by
    by_contra different
    have adj : (X.deleteEdges {e.edge}).Adj d.fst d.snd := deleteEdges_adj.mpr
      ⟨d.adj,fun h=>different (Set.mem_singleton_iff.mp h)⟩
    have first := globally d.fst
    have last := globally d.snd
    rw [dEnds.1,transverse_sign_reachable e adj.reachable,←last,dEnds.2] at first
    cases first
  rcases Sym2.eq_iff.mp same with ⟨fst,snd⟩|⟨fst,snd⟩
  · exact Dart.ext d e (Prod.ext fst snd)
  · have hit := globally d.fst
    rw [dEnds.1,fst,eEnds.2] at hit
    cases hit

theorem three_marked_neighbors_give_pair_deletion_cover (M : Set T)
    (branches : ∀ x∉M,∃ a∈M,∃ b∈M,∃ c∈M,a≠b ∧ a≠c ∧ b≠c ∧
      X.Adj x a ∧ X.Adj x b ∧ X.Adj x c) :
    ∀ (d e : X.Dart) x,∃ m∈M,(X.deleteEdges {d.edge,e.edge}).Reachable x m := by
  classical
  intro d e x
  by_cases root : x∈M
  · exact ⟨x,root,.refl _⟩
  · obtain ⟨a,am,b,bm,c,cm,ab,ac,bc,xa,xb,xc⟩ := branches x root
    let Y := X.deleteEdges {d.edge,e.edge}
    have edge_inj {u v : T} (xu : X.Adj x u) (same : s(x,u)=s(x,v)) : u=v := by
      rcases Sym2.eq_iff.mp same with ⟨_,at_⟩|⟨_,back⟩
      · exact at_
      · exact (xu.ne back.symm).elim
    have hit (y : T) (marked : y∈M) (step : X.Adj x y) (good : s(x,y)∉({d.edge,e.edge} : Set (Sym2 T))) :
        ∃ m∈M,Y.Reachable x m := ⟨y,marked,(deleteEdges_adj.mpr ⟨step,good⟩).reachable⟩
    by_cases ha : s(x,a)∈({d.edge,e.edge} : Set (Sym2 T))
    · by_cases hb : s(x,b)∈({d.edge,e.edge} : Set (Sym2 T))
      · refine hit c cm xc ?_
        intro hc
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb hc
        rcases ha with h|h <;> rcases hb with j|j <;> rcases hc with k|k
        all_goals first | exact ab (edge_inj xa (h.trans j.symm))
                        | exact ac (edge_inj xa (h.trans k.symm))
                        | exact bc (edge_inj xb (j.trans k.symm))
      · exact hit b bm xb hb
    · exact hit a am xa ha

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_sign_injective_on_marked_vertices
