import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteCoreRowsFromPieces

/-! The finite core rows obtained from the actual boundaries
have a common normal coordinate supplied by cofinal compatibility. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
attribute [local instance] Electric.Combing.toGroup WNPlane.projectInstance
noncomputable section

variable {G V T J : Type} [GroupLaw G] [MulAction G V] [Finite J]
variable {X : SimpleGraph V} {seeds : List (Set G)} {ev : T→G}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds) (family : LocalFamily seeds)
variable (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
local notation "D" => (regionDistance (principal seeds 1))
local notation "Bank" => (transverseDualBank project tree distinct included)
local notation "Proj" => (transverseDualProjection project tree distinct included)
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
variable (mark : ∀ i : Orbit G V, OrbitMarking m i)

include moves projectMoves family stabs hyp in
set_option maxHeartbeats 1300000 in
theorem local_core_table_of_principal_boundary_rows
    (edge : X.Dart) (one : ∀ x y,X.Adj x y→Cross G edge.fst edge.snd x y) (safe : WithoutInversions G X)
    (sync : CofinalCompatibleVertexKernels (G:=G) edge.fst edge.snd)
    (vertexNear : ∀ i : Orbit G V, ∃ R,IsQuasiconvex m (MulAction.stabilizer G i.out) R)
    (sep : ∀ i : Orbit G V, QuasiconvexSubgroupSeparability (mark i).marking)
    (B₀ : ℕ) (hyper : Rips.FourPoint D B₀)
    (allBank : ∀ d, (Bank d).Nonempty) (bankInj : Function.Injective Bank)
    (cross : ∀ (a b : X.Dart), Cross G a.fst a.snd b.fst b.snd)
    (apart : ∀ (d : X.Dart) (g : G), Infinite (edgeGroup G d.fst d.snd ⊓
      (edgeGroup G d.fst d.snd).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G d.fst d.snd)
    (H : Subgroup G) (U : Set V) (q : ℕ) (coreNear : IsQuasiconvex m H q)
    (stable : ∀ (h : H) x,h.val • x∈U ↔ x∈U)
    (vertexBank : HasOrbitBank H U)
    (d : J → X.Dart)
    (edgeBank : ∀ a : X.Dart, a.fst∈U → a.snd∈U →
      ∃ (j : J) (h : H), h.val • (d j).fst=a.fst ∧ h.val • (d j).snd=a.snd)
    (g : G) (outside : g∉H) (atA : edge.fst∈U) (atG : g⁻¹ • edge.fst∈U) :
    Nonempty (LocalCoreTable H U edge.fst edge.snd g) := by
  let t := vertexTransport G edge.fst
  let x : G⧸H := t⁻¹ • QuotientGroup.mk g
  let y : G⧸H := t⁻¹ • QuotientGroup.mk (1 : G)
  have different : x≠y := by
    intro eq
    have cosets : (QuotientGroup.mk g : G⧸H)=QuotientGroup.mk 1 := (MulAction.injective t⁻¹) eq
    have read := QuotientGroup.eq.mp cosets
    rw [mul_one] at read
    exact outside (H.inv_mem_iff.mp read)
  have every (i : Orbit G V) : ∃ depth : FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out),
      ∀ N : FiniteIndexNormalSubgroup G,
        N.toSubgroup.comap (MulAction.stabilizer G i.out).subtype≤depth.toSubgroup →
        ∃ row : RepresentativeCoreRow (X:=X) H U N i,
          coreCosetVisible H U i.out x → coreCosetVisible H U i.out y → row.read x≠row.read y := by
    obtain ⟨R,near⟩ := vertexNear i
    let _ : Nontrivial V := nontrivial_of_ne _ _ edge.adj.ne
    obtain ⟨b,adj⟩ := tree.connected.preconnected.exists_adj_of_nontrivial i.out
    let ed : X.Dart := ⟨(i.out,b),adj⟩
    obtain ⟨a,ha⟩ := allBank ed
    let root : {x : Vertices seeds | Proj x=i.out} :=
      ⟨a,transverse_dual_bank_in_chamber project tree distinct included ed ha⟩
    apply finite_core_row_from_piece_covers moves H U stable i vertexBank x y different
    intro z F fin bad outside
    exact visible_principal_core_piece_has_local_cover tree moves project projectMoves distinct included disc family stabs
      m C hyp i (mark i) H U stable z.val R q near coreNear (sep i) B₀ hyper root allBank bankInj cross apart
      d edgeBank bad outside
  choose depth rows using every
  obtain ⟨N,below⟩ := common_normal_vertex_refinement tree moves safe edge.adj one sync depth
  choose row separated using fun i=>rows i N (below i)
  have hx : coreCosetVisible H U (vertexClass G edge.fst).out x := by
    have h := (core_coset_visibility_at_mk H U stable g edge.fst).mpr atG
    have moved := (core_coset_visibility_equivariant H U stable t⁻¹ edge.fst (QuotientGroup.mk g)).mpr h
    have back : t⁻¹ • edge.fst=(vertexClass G edge.fst).out :=
      inv_smul_eq_iff.mpr (vertex_transport_smul G edge.fst).symm
    exact back ▸ moved
  have hy : coreCosetVisible H U (vertexClass G edge.fst).out y := by
    have h := (core_coset_visibility_at_mk H U stable 1 edge.fst).mpr (by simpa only [inv_one,one_smul] using atA)
    have moved := (core_coset_visibility_equivariant H U stable t⁻¹ edge.fst (QuotientGroup.mk 1)).mpr h
    have back : t⁻¹ • edge.fst=(vertexClass G edge.fst).out :=
      inv_smul_eq_iff.mpr (vertex_transport_smul G edge.fst).symm
    exact back ▸ moved
  exact local_core_table_of_representative_rows H U N row moves stable edge g (separated _ hx hy)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.local_core_table_of_principal_boundary_rows
