import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualBanks

/-! Both sides of a transverse edge have the same actual
bank geometry. An edge along a bank reads the same physical
halfspace as the corresponding edge along the opposite bank. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

theorem dual_bank_mate_transports_tangent_edge (U : Set G) {x y : orientedDualBank (seeds:=seeds) U}
    (e : (dualGraph seeds).Adj x.val.val y.val.val) :
    ∃ h : (dualGraph seeds).Adj (dualBankMate U x).val (dualBankMate U y).val,
      discardedHalfspace h=discardedHalfspace e := by
  obtain ⟨p,atX⟩ := dual_bank_mate_edge U x
  obtain ⟨q,atY⟩ := dual_bank_mate_edge U y
  have tangent : (dualGraph seeds).Adj (dualBankMate U x).val (dualBankMate U y).val :=
    SimpleGraph.dist_eq_one_iff_adj.mp
      ((dual_bank_mates_isometric U x y).trans (SimpleGraph.dist_eq_one_iff_adj.mpr e))
  have removedX : U∉(dualBankMate U x).val.chosen :=
    Eq.mp (congrArg (fun V : Set G=>V∉(dualBankMate U x).val.chosen) atX) (discarded_mem_of_edge p).2
  have removedY : U∉(dualBankMate U y).val.chosen :=
    Eq.mp (congrArg (fun V : Set G=>V∉(dualBankMate U y).val.chosen) atY) (discarded_mem_of_edge q).2
  have insideX : U∈x.val.val.chosen :=
    Eq.mp (congrArg (fun V : Set G=>V∈x.val.val.chosen) atX) (discarded_mem_of_edge p).1
  have insideY : U∈y.val.val.chosen :=
    Eq.mp (congrArg (fun V : Set G=>V∈y.val.val.chosen) atY) (discarded_mem_of_edge q).1
  have far : y.val≠dualBankMate U x := by
    intro eq
    exact removedX ((congrArg (fun z : Vertices seeds=>U∈z.val.chosen) eq) ▸ insideY)
  have diagonal : x.val≠dualBankMate U y := by
    intro eq
    exact removedY ((congrArg (fun z : Vertices seeds=>U∈z.val.chosen) eq) ▸ insideX)
  exact ⟨tangent,(parallel_square_edges_discard_same_halfspace e q p tangent far diagonal).1.symm⟩

variable (disc : Discrete seeds)

theorem dual_bank_mate_equivariant (g : G) (U V : Set G) (reads : shifted g U=V) :
    letI := vertexAction disc
    ∀ (x : orientedDualBank (seeds:=seeds) U),
      ∃ y : orientedDualBank (seeds:=seeds) V, y.val=g • x.val ∧
        dualBankMate V y=g • dualBankMate U x := by
  let _ := vertexAction disc
  intro x
  obtain ⟨e,whereE⟩ := dual_bank_mate_edge U x
  have translates := edge_wall_through_translation disc g e
  have coordinate := congrArg (fun w : OrientedWalls seeds => w.val) translates
  change discardedHalfspace (translate_edge g e)=shifted g (discardedHalfspace e) at coordinate
  have value : discardedHalfspace (translate_edge g e)=V := coordinate.trans
    ((congrArg (shifted g) whereE).trans reads)
  let y : orientedDualBank (seeds:=seeds) V := ⟨g • x.val,⟨g • dualBankMate U x,translate_edge g e,value⟩⟩
  exact ⟨y,rfl,dual_bank_mate_unique V y (translate_edge g e) value⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T : Type} [GroupLaw G] {seeds : List (Set G)} {X : SimpleGraph T}
variable (project : G→T) (tree : X.IsTree)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart,transverseTrace project d∈orbits seeds)

theorem transverse_dual_bank_eq_oriented_bank (d : X.Dart) :
    transverseDualBank project tree distinct included d=orientedDualBank (seeds:=seeds) (transverseTrace project d) := by
  ext x
  constructor
  · rintro ⟨e,haveEnds,rfl⟩
    exact ⟨e.tip,e.edge,(transverse_dual_edge_iff project tree distinct included e.edge d).mp haveEnds⟩
  · rintro ⟨y,e,read⟩
    exact ⟨⟨x,y,e⟩,(transverse_dual_edge_iff project tree distinct included e d).mpr read,rfl⟩

theorem transverse_dual_bank_convex (d : X.Dart) :
    Convex (regionDistance (principal seeds 1)) (transverseDualBank project tree distinct included d) := by
  rw [transverse_dual_bank_eq_oriented_bank project tree distinct included d]
  exact oriented_dual_bank_convex _

theorem transverse_dual_bank_in_chamber (d : X.Dart) :
    transverseDualBank project tree distinct included d⊆
      {x : Vertices seeds | transverseDualProjection project tree distinct included x=d.fst} := by
  rintro _ ⟨e,read,rfl⟩
  exact read.1

theorem transverse_dual_banks_have_common_chart (d : X.Dart) :
    ∃ f : transverseDualBank project tree distinct included d ≃
      transverseDualBank project tree distinct included d.symm,
      ∀ x y, (regionDistance (principal seeds 1)).d (f x).val (f y).val =
        (regionDistance (principal seeds 1)).d x.val y.val := by
  let U := transverseTrace project d
  have A := transverse_dual_bank_eq_oriented_bank project tree distinct included d
  have B := (transverse_dual_bank_eq_oriented_bank project tree distinct included d.symm).trans
    (congrArg (orientedDualBank (seeds:=seeds)) (transverse_trace_reverse project tree d))
  let left : transverseDualBank project tree distinct included d ≃ orientedDualBank (seeds:=seeds) U :=
    { toFun := fun x=>⟨x.val,A ▸ x.property⟩
      invFun := fun x=>⟨x.val,A.symm ▸ x.property⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl }
  let right : orientedDualBank (seeds:=seeds) Uᶜ ≃ transverseDualBank project tree distinct included d.symm :=
    { toFun := fun x=>⟨x.val,B.symm ▸ x.property⟩
      invFun := fun x=>⟨x.val,B ▸ x.property⟩
      left_inv := fun _=>Subtype.ext rfl
      right_inv := fun _=>Subtype.ext rfl }
  let f := left.trans ((dualBanksEquiv (seeds:=seeds) U).trans right)
  refine ⟨f,?_⟩
  intro x y
  exact dual_bank_mates_isometric U (left x) (left y)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_dual_banks_have_common_chart
