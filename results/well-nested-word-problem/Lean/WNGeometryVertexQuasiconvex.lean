import WNGeometryOrientationCore
import WNGeometryHalfspaces

/-! For the Cayley halfspaces here, vertex stabilizers are quasiconvex
directly in the ordinary word metric. This does not require a CAT(0)
realisation, a cocompactness theorem or a boundary argument. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)}

theorem core_at_base (m:Marking ev) (v:Orientation seeds) (fin:(v.chosen\(principal seeds 1).chosen).Finite) :
    ∃R:Nat,Core m v R 1 := by
  classical
  let F := fin.toFinset
  let witness (U:Set G) := if yes:U.Nonempty then yes.choose else 1
  let O := wordDistance m
  let R := (F.toList.map (fun U=>O.d 1 (witness U))).sum
  refine ⟨R,?_⟩
  intro U selected
  by_cases inside:(1:G)∈U
  · exact ⟨1,inside,by rw [O.refl]; omega⟩
  obtain ⟨z,hz,_⟩ := v.coherent U selected U selected
  have nonempty : U.Nonempty := ⟨z,hz⟩
  have inpool : U∈F := fin.mem_toFinset.mpr ⟨selected,fun p=>inside p.2⟩
  exact ⟨witness U,by simpa [witness,nonempty] using nonempty.choose_spec,
    List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem (Finset.mem_toList.mpr inpool))⟩

theorem quasiconvex_of_finite_changes (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite)
    (Q:Nat) (half:∀U∈orbits seeds,SetConvex (wordDistance m) U Q) (v:Orientation seeds)
    (fin:(v.chosen \ (principal seeds 1).chosen).Finite) :
    ∃K,IsQuasiconvex m (orientationStabilizer v) K := by
  obtain ⟨R,base⟩ := core_at_base m v fin
  have centered (x:G) (hx:x∈orientationStabilizer v) : Core m v R x := by
    have e := (fixed_iff x⁻¹ v).mp ((orientationStabilizer v).inv_mem hx)
    rw [inv_inv] at e
    simpa [e] using core_transport m x 1 v R base
  obtain ⟨K,cobounded⟩ := core_cobounded m seeds disc v (3*R+C+Q)
  refine ⟨K,?_⟩
  intro a start finish i hi
  apply cobounded
  intro U hu
  exact thick_arc m C hyp U Q (half U (v.contained hu)) R a (centered _ start U hu) (centered _ finish U hu) i hi

theorem vertex_quasiconvex (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite)
    (Q:Nat) (half:∀U∈orbits seeds,SetConvex (wordDistance m) U Q) (v:Orientation seeds)
    (reach:(dualGraph seeds).Reachable (principal seeds 1) v) :
    ∃K,IsQuasiconvex m (orientationStabilizer v) K := by
  obtain ⟨path⟩:=reach
  exact quasiconvex_of_finite_changes m C hyp disc Q half v (walk_bound path.reverse).1

#print axioms vertex_quasiconvex
end WellNestedWordProblem.Geometry.Walls
