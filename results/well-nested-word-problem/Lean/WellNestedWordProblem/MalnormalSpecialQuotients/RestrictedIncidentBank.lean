import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalBoundaryBankStabilizers

/-! Translates of distinct incident boundaries have uniformly
bounded overlap in a proper principal dual. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {seeds : List (Set G)}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds) (family : LocalFamily seeds)
local notation "Bank" => (transverseDualBank project tree distinct included)
variable (v : V)
local notation "A" => (MulAction.stabilizer G v)

include moves projectMoves family in
theorem incident_bank_has_restricted_orbit_bank (d : X.Dart) (atV : d.fst=v) :
    letI := vertexAction disc
    letI := MulAction.compHom (Vertices seeds) (A).subtype
    HasOrbitBank (MulAction.stabilizer (A) (Bank d)) (Bank d) := by
  let _ := vertexAction disc
  let _ := MulAction.compHom (Vertices seeds) (A).subtype
  obtain ⟨J,fJ,r,all⟩ := transverse_dual_bank_orbit_bank project tree distinct included moves projectMoves disc family d
  refine ⟨J,fJ,r,?_⟩
  ext x
  constructor
  · rintro ⟨j,g,rfl⟩
    have root : r j∈Bank d := all ▸ ⟨j,1,one_smul _ _⟩
    change g.val.val • r j∈Bank d
    have equal : g.val.val • Bank d = Bank d := g.property
    exact Eq.mp (congrArg (fun bank => g.val.val • r j ∈ bank) equal) (Set.smul_mem_smul_set root)
  · intro hx
    obtain ⟨j,g,rfl⟩ := all.symm ▸ hx
    let h : A := ⟨g.val,atV ▸ g.property.1⟩
    have fix : translateTreeDart moves g.val d=d := Dart.ext _ _ (Prod.ext g.property.1 g.property.2)
    have keep : h • Bank d = Bank d := (principal_boundary_bank_moves tree moves project projectMoves
      distinct included disc g.val d).trans (congrArg Bank fix)
    exact ⟨j,⟨h,keep⟩,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.incident_bank_has_restricted_orbit_bank
