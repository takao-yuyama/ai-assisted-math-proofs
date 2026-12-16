import WellNestedWordProblem.MalnormalSpecialQuotients.OriginalTransverseTraces
import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseDualBoundaryBanks

/-! The original transverse walls produce nonempty boundaries.
Their common chart intertwines the marked edge stabilizer
actions as well as the distances in the principal dual. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.Geometry.Transverse
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)

include tree moves in
theorem original_transverse_traces_nonempty {u v : V} (edge : X.Adj u v)
    (one : ∀ x y, X.Adj x y → Cross G u v x y)
    (large : Infinite (edgeGroup G u v)) (proper : edgeGroup G u v ≠ MulAction.stabilizer G v)
    (apart : ∀ g : G, Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G u v) :
    ∀ d : X.Dart, (transverseTrace (fun g : G => g • u) d).Nonempty := by
  let e : X.Dart := ⟨(u,v),edge⟩
  obtain ⟨a,ha,b,hb,_,_,ab,_,_,va,vb,_⟩ :=
    stabilizer_has_three_marked_neighbors moves edge large proper apart
  have side : ∃ h : G, transverseSign e.symm (h • u) = true := by
    have next : ∃ x ∈ MulAction.orbit G u, x ≠ u ∧ X.Adj v x := by
      by_cases h : a = u
      · exact ⟨b,hb,fun eq=>ab (h.trans eq.symm),vb⟩
      · exact ⟨a,ha,h,va⟩
    obtain ⟨x,⟨g,rfl⟩,ne,adj⟩ := next
    have stays : (X.deleteEdges {e.symm.edge}).Adj v (g • u) := by
      refine deleteEdges_adj.mpr ⟨adj, fun bad => ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨_,eq⟩|⟨h,_⟩
      · exact ne eq
      · exact edge.ne h.symm
    exact ⟨g,(transverse_sign_reachable e.symm stays.reachable).symm.trans
      (transverse_sign_at_endpoints tree e.symm).1⟩
  intro d
  obtain ⟨g,⟨left,right⟩|⟨left,right⟩⟩ := one d.fst d.snd d.adj
  · have eq : translateTreeDart moves g e = d := Dart.ext _ _ (Prod.ext left right)
    refine ⟨g,?_⟩
    change transverseSign d (g • u) = true
    rw [←eq]
    exact (transverse_sign_moves moves g e u).trans (transverse_sign_at_endpoints tree e).1
  · obtain ⟨h, atH⟩ := side
    have eq : translateTreeDart moves g e.symm = d := Dart.ext _ _ (Prod.ext right left)
    refine ⟨g*h,?_⟩
    change transverseSign d ((g*h) • u) = true
    rw [←eq,mul_smul]
    exact (transverse_sign_moves moves g e.symm (h • u)).trans atH

variable {seeds : List (Set G)}
variable (disc : Discrete seeds)
variable (project : G → V) (projectMoves : ∀ g h : G, project (g*h) = g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ e : X.Dart, transverseTrace project e ∈ orbits seeds)
local notation "Bank" => transverseDualBank project tree distinct included
local notation "D" => regionDistance (principal seeds 1)

include moves projectMoves in
theorem transverse_dual_banks_have_equivariant_common_chart (e : X.Dart) :
    letI := vertexAction disc
    ∃ f : Bank e ≃ Bank e.symm,
      (∀ x y, (D).d (f x).val (f y).val = (D).d x.val y.val) ∧
      ∀ (g : edgeGroup G e.fst e.snd) (x y : Bank e),
        g.val • x.val = y.val ↔ g.val • (f x).val = (f y).val := by
  let _ := vertexAction disc
  let U := transverseTrace project e
  have A := transverse_dual_bank_eq_oriented_bank project tree distinct included e
  have B := (transverse_dual_bank_eq_oriented_bank project tree distinct included e.symm).trans
    (congrArg (orientedDualBank (seeds:=seeds)) (transverse_trace_reverse project tree e))
  let left : Bank e ≃ orientedDualBank (seeds:=seeds) U :=
    { toFun := fun x=>⟨x.val,A ▸ x.property⟩
      invFun := fun x=>⟨x.val,A.symm ▸ x.property⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl }
  let right : orientedDualBank (seeds:=seeds) Uᶜ ≃ Bank e.symm :=
    { toFun := fun x=>⟨x.val,B.symm ▸ x.property⟩
      invFun := fun x=>⟨x.val,B ▸ x.property⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl }
  let f := left.trans ((dualBanksEquiv (seeds:=seeds) U).trans right)
  refine ⟨f,fun x y=>dual_bank_mates_isometric U (left x) (left y),?_⟩
  intro g x y
  have atE : translateTreeDart moves g.val e = e := Dart.ext _ _ (Prod.ext g.property.1 g.property.2)
  have shift : shifted g.val U = U := by
    change shifted g.val (transverseTrace project e) = transverseTrace project e
    rw [shifted_transverse_trace project moves projectMoves g.val e,atE]
  obtain ⟨z,zRead,zMate⟩ := dual_bank_mate_equivariant disc g.val U U shift (left x)
  let t := left.symm z
  have moved : t.val = g.val • x.val := zRead
  have mate : (f t).val = g.val • (f x).val := by
    change dualBankMate U (left (left.symm z)) = g.val • dualBankMate U (left x)
    rwa [left.apply_symm_apply]
  constructor
  · intro h
    have h' : t=y := Subtype.ext (moved.trans h)
    exact (h' ▸ mate).symm
  · intro h
    have h' : t=y := f.injective (Subtype.ext (mate.trans h))
    exact (h' ▸ moved).symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.original_transverse_traces_nonempty
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_dual_banks_have_equivariant_common_chart
