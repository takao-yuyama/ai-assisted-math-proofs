import WNGeometryDualGraph
import WNGeometryQuasiconvexTransport
import Mathlib.Data.Set.Finite.Powerset

/-! The thick intersection of the halfspaces selected by an orientation
has finite quotient by its stabilizer. Indeed, moving a point to the
identity determines the orientation from walls crossing a fixed finite ball. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {seeds:List (Set G)}

@[ext] theorem Orientation.ext_chosen {v u:Orientation seeds} (eq:v.chosen=u.chosen) : v=u := by
  cases v; cases u; congr

theorem shifted_compl (g:G) (U:Set G) : shifted g Uᶜ=(shifted g U)ᶜ := rfl

def translateChoice (g:G) (v:Orientation seeds) : Orientation seeds where
  chosen := {U | shifted g⁻¹ U∈v.chosen}
  contained := by
    intro U h
    have sel := shift_orbit seeds g (v.contained h)
    rwa [shift_shift_inv] at sel
  opposite U h := by
    change shifted g⁻¹ Uᶜ∈v.chosen ↔ shifted g⁻¹ U∉v.chosen
    rw [shifted_compl]
    exact v.opposite _ (shift_orbit seeds g⁻¹ h)
  coherent U h V k := by
    obtain ⟨x,u,v⟩ := v.coherent _ h _ k
    change (g⁻¹)⁻¹*x∈U at u; change (g⁻¹)⁻¹*x∈V at v
    exact ⟨g*x,by simpa using u,by simpa using v⟩

@[simp] theorem translateChoice_one (v:Orientation seeds) : translateChoice 1 v=v := by
  apply Orientation.ext_chosen; ext U; change shifted (1:G)⁻¹ U∈v.chosen ↔ U∈v.chosen; simp

theorem translateChoice_mul (g h:G) (v:Orientation seeds) : translateChoice g (translateChoice h v)=translateChoice (g*h) v := by
  apply Orientation.ext_chosen; ext U
  change shifted h⁻¹ (shifted g⁻¹ U)∈v.chosen ↔ shifted (g*h)⁻¹ U∈v.chosen
  rw [shift_shift,mul_inv_rev]

theorem fixed_iff (g:G) (v:Orientation seeds) : g∈orientationStabilizer v ↔ translateChoice g⁻¹ v=v := by
  constructor
  · intro s; apply Orientation.ext_chosen; ext U
    change shifted (g⁻¹)⁻¹ U∈v.chosen ↔ U∈v.chosen; simpa using s U
  · intro eq U
    have e := congrArg (fun w:Orientation seeds=>U∈w.chosen) eq
    change (shifted (g⁻¹)⁻¹ U∈v.chosen)=(U∈v.chosen) at e
    simpa using Iff.of_eq e

/-- Simultaneous ordinary neighbourhood of all the chosen halfspaces. -/
def Core (m:Marking ev) (v:Orientation seeds) (R:Nat) (x:G) :=
  ∀U∈v.chosen,∃y∈U,(wordDistance m).d x y≤R

theorem core_transport (m:Marking ev) (g x:G) (v:Orientation seeds) (R:Nat)
    (h:Core m v R x) : Core m (translateChoice g v) R (g*x) := by
  intro U selected
  obtain ⟨y,mem,dist⟩ := h (shifted g⁻¹ U) selected
  refine ⟨g*y,?_,(MullerSchupp.CenterGeometry.dist_translate m.norm g x y).le.trans dist⟩
  change (g⁻¹)⁻¹*y∈U at mem; simpa using mem

private theorem determined (p:Orientation seeds) : Function.Injective (fun v:Orientation seeds=>v.chosen\p.chosen) := by
  intro v u same
  apply Orientation.ext_chosen; ext A
  have into {v u:Orientation seeds} (eq:v.chosen\p.chosen=u.chosen\p.chosen) (h:A∈v.chosen) : A∈u.chosen := by
    by_cases hp:A∈p.chosen
    · by_contra notin
      have opp := (u.opposite A (v.contained h)).mpr notin
      have off : Aᶜ∉p.chosen := fun q=>(p.opposite A (v.contained h)).mp q hp
      have conflict : Aᶜ∈v.chosen\p.chosen := eq ▸ (show Aᶜ∈u.chosen\p.chosen from ⟨opp,off⟩)
      exact (v.opposite A (v.contained h)).mp conflict.1 h
    · exact (show A∈u.chosen\p.chosen from eq ▸ (show A∈v.chosen\p.chosen from ⟨h,hp⟩)).1
  exact ⟨into same,into same.symm⟩

theorem finite_core_choices (m:Marking ev) (seeds:List (Set G))
    (disc:∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite) (R:Nat) :
    {v:Orientation seeds | Core m v R 1}.Finite := by
  classical
  let B := (MullerSchupp.Treewidth.finiteBall m 1 R).toFinset
  let F (y:G) := {U | U∈orbits seeds ∧ changes 1 y U}
  let P := ⋃y∈(B:Set G),F y
  have finite : P.Finite := B.finite_toSet.biUnion (fun y _=>disc 1 y)
  apply Set.Finite.of_injOn (f:=fun v:Orientation seeds=>v.chosen\(principal seeds 1).chosen) (t:=𝒫 P) _ (determined _).injOn finite.powerset
  intro v near U h
  obtain ⟨y,hy,dist⟩ := near U h.1
  have mem : y∈B := List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 y R dist)
  have wall := v.contained h.1
  exact Set.mem_iUnion₂.mpr ⟨y,mem,wall,fun same=>h.2 ⟨wall,same.mpr hy⟩⟩

theorem core_cobounded (m:Marking ev) (seeds:List (Set G)) (disc:∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite)
    (v:Orientation seeds) (R:Nat) :
    ∃K,∀x,Core m v R x → ∃h∈orientationStabilizer v,(wordDistance m).d x h≤K := by
  classical
  let F := (finite_core_choices m seeds disc R).toFinset
  let rep (u:Orientation seeds) := if yes:∃g:G,translateChoice g⁻¹ v=u then yes.choose else 1
  let O := wordDistance m
  let K := (F.toList.map (fun u=>O.d 1 (rep u))).sum
  refine ⟨K,?_⟩
  intro x member
  let u := translateChoice x⁻¹ v
  have hit : ∃g:G,translateChoice g⁻¹ v=u := ⟨x,rfl⟩
  have placed : translateChoice (rep u)⁻¹ v=u := by simpa [rep,hit] using hit.choose_spec
  have finite : u∈F := by
    apply (finite_core_choices m seeds disc R).mem_toFinset.mpr
    simpa [u] using core_transport m x⁻¹ x v R member
  have size : O.d 1 (rep u)≤K := List.single_le_sum (fun a _=>Nat.zero_le a) _ (List.mem_map_of_mem (Finset.mem_toList.mpr finite))
  refine ⟨x*(rep u)⁻¹,(fixed_iff _ v).mpr ?_,?_⟩
  · rw [mul_inv_rev,inv_inv,←translateChoice_mul]
    change translateChoice (rep u) u=v
    calc
      _ = translateChoice (rep u) (translateChoice (rep u)⁻¹ v) := congrArg (translateChoice (rep u)) placed.symm
      _ = v := by rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]
  · have e := MullerSchupp.CenterGeometry.dist_translate m.norm (x*(rep u)⁻¹) (rep u) 1
    change O.d ((x*(rep u)⁻¹)*rep u) ((x*(rep u)⁻¹)*1)=O.d (rep u) 1 at e
    change O.d x (x*(rep u)⁻¹)≤K
    simpa [O.symm (rep u) 1] using e.le.trans ((O.symm (rep u) 1).le.trans size)

#print axioms core_cobounded
end WellNestedWordProblem.Geometry.Walls
