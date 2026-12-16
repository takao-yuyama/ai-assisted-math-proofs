import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseDualProjection
import WellNestedWordProblem.CubicalGeometry.CrossingContactCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.CutChambers

/-! Fibres of the projection to the Bass–Serre tree are
convex. The chambers and the banks over a transverse tree
edge have finite orbit sets for the corresponding stabilizers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3500000
noncomputable section

variable {G T : Type} [GroupLaw G] {seeds : List (Set G)} {X : SimpleGraph T}
variable (project : G→T) (tree : X.IsTree)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart,transverseTrace project d∈orbits seeds)

local notation "P" => (transverseDualProjection project tree distinct included)
local notation "D" => (regionDistance (principal seeds 1))

theorem transverse_dual_chamber_convex (t : T) : Convex D {v : Vertices seeds | P v=t} := by
  intro x hx y hy z between
  have mid : Between x.val z.val y.val :=
    ⟨x.property.symm.trans z.property,z.property.symm.trans y.property,between⟩
  apply tree_vertex_unique_from_reading project tree (transverse_projection_reads project tree distinct included z)
  intro d
  have rx := transverse_projection_reads project tree distinct included x d
  have ry := transverse_projection_reads project tree distinct included y d
  change P x=t at hx
  change P y=t at hy
  rw [hx] at rx
  rw [hy] at ry
  constructor
  · intro old
    by_contra nope
    have left := (x.val.opposite _ (included d)).mpr (fun h=>nope (rx.mp h))
    have right := (y.val.opposite _ (included d)).mpr (fun h=>nope (ry.mp h))
    exact (z.val.opposite _ (included d)).mp (common_of_between mid ⟨left,right⟩) old
  · exact fun yes=>common_of_between mid ⟨rx.mpr yes,ry.mpr yes⟩

theorem transverse_dual_edge_iff {a b : Vertices seeds} (e : (dualGraph seeds).Adj a.val b.val) (d : X.Dart) :
    P a=d.fst ∧ P b=d.snd ↔ discardedHalfspace e=transverseTrace project d := by
  constructor
  · rintro ⟨up,down⟩
    have ne : P a≠P b := fun eq=>d.adj.ne (up.symm.trans (eq.trans down))
    obtain ⟨c,atA,atB,read⟩ := (dual_step_projects_to_geometric_tree project tree distinct included e).resolve_left ne
    have eq : c=d := Dart.ext _ _ (Prod.ext (atA.symm.trans up) (atB.symm.trans down))
    exact eq ▸ read
  · intro read
    have old : transverseTrace project d∈a.val.chosen := read ▸ (discarded_mem_of_edge e).1
    have new : transverseTrace project d∉b.val.chosen := by rw [←read];exact (discarded_mem_of_edge e).2
    exact dual_step_reads_exact_tree_edge project tree distinct included e d old new

variable [MulAction G T]
variable (moves : ∀ g : G,∀ {x y},X.Adj x y→X.Adj (g • x) (g • y))
variable (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (disc : Discrete seeds) (family : LocalFamily seeds)

include family projectMoves moves in
theorem transverse_dual_chamber_orbit_bank (t : T) :
    letI := vertexAction disc
    HasOrbitBank (MulAction.stabilizer G t) {v : Vertices seeds | P v=t} := by
  let _ := vertexAction disc
  let Z := WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.Orbit G (Vertices seeds)
  let _ : Finite Z := finite_cubical_vertex_orbits disc family
  have base : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Vertices seeds)) := by
    refine ⟨Z,inferInstance,fun i=>i.out,Set.Subset.antisymm (Set.subset_univ _) ?_⟩
    intro x _
    let i : Z := ⟦x⟧
    obtain ⟨g,eq⟩ := Quotient.exact (Quotient.out_eq i).symm
    exact ⟨i,⟨g,Subgroup.mem_top _⟩,eq⟩
  exact equivariant_fiber_orbit_bank base P
    (transverse_projection_equivariant project tree distinct included moves projectMoves disc) t

def transverseDualBank (d : X.Dart) : Set (Vertices seeds) :=
  Germ.base '' {a : Germ seeds | P a.base=d.fst ∧ P a.tip=d.snd}

include projectMoves family moves in
theorem transverse_dual_bank_orbit_bank (d : X.Dart) :
    letI := vertexAction disc
    HasOrbitBank (edgeGroup G d.fst d.snd) (transverseDualBank project tree distinct included d) := by
  let _ := vertexAction disc
  let _ := germAction disc
  obtain ⟨R,cover,_⟩ := germ_orbits disc family
  have base : HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Germ seeds)) := by
    refine ⟨R,inferInstance,fun r=>r.val,Set.Subset.antisymm (Set.subset_univ _) ?_⟩
    intro e _
    obtain ⟨g,mem⟩ := cover e
    exact ⟨⟨g • e,mem⟩,⟨g⁻¹,Subgroup.mem_top _⟩,inv_smul_smul g e⟩
  let value (e : Germ seeds) := (P e.base,P e.tip)
  have equiv (g : G) (e : Germ seeds) : value (g • e)=g • value e :=
    Prod.ext (transverse_projection_equivariant project tree distinct included moves projectMoves disc g e.base)
      (transverse_projection_equivariant project tree distinct included moves projectMoves disc g e.tip)
  have parts : MulAction.stabilizer G (d.fst,d.snd)=edgeGroup G d.fst d.snd := by
    ext g
    exact Prod.ext_iff
  have bank := equivariant_image_orbit_bank (equivariant_fiber_orbit_bank base value equiv (d.fst,d.snd))
    (Germ.base (seeds:=seeds)) (fun _ _=>rfl)
  change HasOrbitBank (edgeGroup G d.fst d.snd) (Germ.base '' {a : Germ seeds | P a.base=d.fst ∧ P a.tip=d.snd})
  rw [←parts]
  convert bank using 2
  ext e
  change (P e.base=d.fst ∧ P e.tip=d.snd) ↔ (P e.base,P e.tip)=(d.fst,d.snd)
  exact ⟨fun h=>Prod.ext h.1 h.2,fun h=>⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_dual_bank_orbit_bank
