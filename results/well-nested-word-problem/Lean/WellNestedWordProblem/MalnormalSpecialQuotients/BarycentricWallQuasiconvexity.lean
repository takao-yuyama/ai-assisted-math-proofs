import WellNestedWordProblem.MalnormalSpecialQuotients.BarycentricTree
import WellNestedWordProblem.MalnormalSpecialQuotients.WallSupportThroughMidpoints
import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantFiniteFibers
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexCutStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.WallStabilizerQuasiconvexity

/-! A subgroup supported on a subtree of the subdivided tree is
controlled by its local stabilizers. Compressing to primary vertices
lets the original geometric edge orbit control all overlaps. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {V : Type} {X : SimpleGraph V} (tree : X.IsTree) (o : V)

private theorem midpoint_inside_support (S : Set (Node tree o))
    (paths : ∀ x∈S,∀ y∈S,∃ p : (graph tree o).Walk x y,p.IsPath ∧ ∀ z∈p.support,z∈S)
    (d : X.Dart) (atLeft : Sum.inl d.fst∈S) (atRight : Sum.inl d.snd∈S) :
    Sum.inr (dartMidpoint tree o d)∈S := by
  let half := dart_half_edges tree o d
  let p : (graph tree o).Walk (.inl d.fst) (.inl d.snd) := .cons half.1 (.cons half.2 .nil)
  have simple : p.IsPath := by
    have distinct : d.fst≠d.snd := d.adj.ne
    simp [p,Walk.isPath_def,distinct]
  obtain ⟨q,path,inside⟩ := paths _ atLeft _ atRight
  have same := ((is_tree tree o).isAcyclic.subsingleton_path _ _).elim
    (⟨p,simple⟩ : (graph tree o).Path _ _) ⟨q,path⟩
  have eq : p=q := congrArg Subtype.val same
  apply inside
  rw [←eq]
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private theorem support_with_no_primary_is_singleton {S : Set (Node tree o)}
    (paths : ∀ x∈S,∀ y∈S,∃ p : (graph tree o).Walk x y,p.IsPath ∧ ∀ z∈p.support,z∈S)
    (no : ∀ v : V,Sum.inl v∉S) {x y : Node tree o} (hx : x∈S) (hy : y∈S) : x=y := by
  cases x with
  | inl u => exact (no u hx).elim
  | inr m =>
    obtain ⟨p,_,inside⟩ := paths _ hx _ hy
    cases p with
    | nil => rfl
    | @cons _ z _ step tail =>
      obtain ⟨v,rfl⟩ := goes_to_primary tree o m step
      exact (no v (inside _ (List.mem_cons_of_mem _ tail.start_mem_support))).elim

variable {G T : Type} [GroupLaw G] [MulAction G V] {ev : T→G}
variable (moves : WNPlane.TreeAction.Preserves G X)

set_option maxHeartbeats 1000000 in
theorem subgroup_supported_in_subdivision_is_quasiconvex (m : Marking ev)
    (safe : WithoutInversions G X) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (e : X.Dart) (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty)
    (Q : ℕ) (edgeQC : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G))
    (H : Subgroup G) (S : Set (Node tree o)) (live : S.Nonempty)
    (nodes : letI := action tree o moves; HasOrbitBank H S)
    (paths : ∀ x∈S,∀ y∈S,∃ p : (graph tree o).Walk x y,p.IsPath ∧ ∀ z∈p.support,z∈S)
    (localQC : letI := action tree o moves
      ∀ z∈S,∃ R,SetConvex (wordDistance m) ((H⊓MulAction.stabilizer G z : Subgroup G) : Set G) R) :
    ∃ R,IsQuasiconvex m H R := by
  classical
  let _ := action tree o moves
  let _ := treeDartAction (G:=G) moves
  have stable (g : H) {z : Node tree o} (hz : z∈S) : g.val • z∈S := by
    obtain ⟨I,_,u,read⟩ := nodes
    obtain ⟨i,h,eq⟩ := read.symm ▸ hz
    rw [←read]
    exact ⟨i,g*h,by change (g.val*h.val) • u i=g.val • z;rw [mul_smul,eq]⟩
  let P : Set V := Sum.inl ⁻¹' S
  by_cases primary : P.Nonempty
  · obtain ⟨v,hv⟩ := primary
    have vertexBank : HasOrbitBank H P := by
      apply equivariant_preimage_of_orbit_bank_with_finite_fibers nodes Sum.inl
        (fun g x=>(smul_primary tree o moves g x).symm)
      intro z
      exact Finite.of_injective (fun (_ : {x : V // Sum.inl x=z})=>PUnit.unit)
        (fun x y _=>Subtype.ext (Sum.inl.inj (x.property.trans y.property.symm)))
    have midpoints := equivariant_preimage_of_orbit_bank_with_finite_fibers nodes
      (fun d : X.Dart=>Sum.inr (dartMidpoint tree o d)) (dart_midpoint_natural tree o moves)
      (dart_midpoint_finite_fibers tree o)
    have edgeBank : HasOrbitBank H {d : X.Dart | d.fst∈P ∧ d.snd∈P} := by
      apply orbit_bank_of_stable_subset midpoints
      · rintro d ⟨l,r⟩
        exact midpoint_inside_support tree o S paths d l r
      · rintro g d ⟨l,r⟩
        exact ⟨stable g l,stable g r⟩
    refine tree_supported_subgroup_quasiconvex_of_local_pieces moves m tree safe C hyp e one Q edgeQC almost
      H P v hv vertexBank edgeBank ?_ ?_
    · intro x hx y hy
      obtain ⟨p,_,inside⟩ := paths _ hx _ hy
      obtain ⟨q,read⟩ := compress_walk_through_midpoints (goes_to_midpoint tree o) (goes_to_primary tree o)
        (bypass_midpoint tree o) p
      exact ⟨q.bypass,q.bypass_isPath,fun z hz=>inside _ (read z (q.support_bypass_subset_support hz))⟩
    · intro x hx
      have eq : MulAction.stabilizer G (Sum.inl x : Node tree o)=MulAction.stabilizer G x := by
        ext g
        change g • (Sum.inl x : Node tree o)=Sum.inl x ↔ g • x=x
        rw [smul_primary tree o moves]
        exact Sum.inl_injective.eq_iff
      simpa only [eq] using localQC (.inl x) hx
  · obtain ⟨z,hz⟩ := live
    have no (v : V) : Sum.inl v∉S := fun h=>primary ⟨v,h⟩
    have sub : H≤MulAction.stabilizer G z := by
      intro g hg
      exact support_with_no_primary_is_singleton tree o paths no (stable ⟨g,hg⟩ hz) hz
    change ∃ R,SetConvex (wordDistance m) (H : Set G) R
    simpa only [inf_eq_left.mpr sub] using localQC z hz

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.subgroup_supported_in_subdivision_is_quasiconvex
