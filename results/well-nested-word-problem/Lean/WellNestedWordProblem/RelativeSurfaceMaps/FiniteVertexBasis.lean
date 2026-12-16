import WellNestedWordProblem.RelativeSurfaceMaps.GroupDiagram
import WNBassVertexMultiwords
import Mathlib.Data.ZMod.Basic

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable (v : Orbit a) (gen : ∀ q, Rim (a := a) (representative d q))
variable (span : ∀ q (z : Rim (a := a) (representative d q)), ∃ n : ℤ, gen q ^ n = z)

include span in
/-- A homomorphism from one vertex group which kills the incident
edge groups extends by killing all other vertex groups and all
edge transports. -/
theorem extend_vanishing_vertex {Z : Type} [Group Z] (no : NoInversion a)
    (φ : Fix a (d.point v) →* Z)
    (kills : ∀ i : Ports d v, φ (valueAtPort d v gen i) = 1) :
    ∃ ψ : G →* Z, ∀ x : Fix a (d.point v), ψ (x : G) = φ x := by
  classical
  let f : LabelFamily (Z := Z) d := fun o => if h : o = v then h.symm ▸ φ else 1
  have read (x : Fix a (d.point v)) : f v x = φ x := by simp [f]
  have kill_other (o : Orbit a) (i : Ports d o) : f o (valueAtPort d o gen i) = 1 := by
    by_cases eq : o = v
    · subst o
      rw [read]
      exact kills i
    · simp [f,eq]
  have ok : Agreement f (fun _ => 1) := by
    apply cyclic_agreement f _ gen span
    intro q
    let e := representative d q
    have l := kill_other (orbitOf a e.src) (.inl ⟨q,rfl⟩)
    have r := kill_other (orbitOf a e.dst) (.inr ⟨q,rfl⟩)
    simpa only [e,valueAtPort,one_mul,inv_one,mul_one] using l.trans r.symm
  obtain ⟨ψ, rule, _⟩ := realizes_agreement d f (fun _ => 1) no ok (fun _ _ => rfl)
  exact ⟨ψ,fun x => (rule.1 v x).trans (read x)⟩

theorem finite_homs (G Z : Type) [Group G] [Group Z] [Group.FG G] [Finite Z] :
    Finite (G →* Z) := by
  obtain ⟨X,hX,π,sur⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp (inferInstance : Group.FG G)
  let _ := hX
  let restrict (φ : G →* Z) (x : X) := φ (π (FreeGroup.of x))
  apply Finite.of_injective restrict
  intro φ ψ eq
  have composites : φ.comp π = ψ.comp π := FreeGroup.ext_hom _ _ (congrFun eq)
  ext z
  obtain ⟨y,rfl⟩ := sur z
  exact DFunLike.congr_fun composites y

variable {X : Type} [DecidableEq X] (basis : Fix a (d.point v) ≃* FreeGroup X)

noncomputable def incidentLetters [Fintype (Ports d v)] : Finset X :=
  Finset.univ.biUnion (fun i : Ports d v => ((basis (valueAtPort d v gen i)).toWord.map Prod.fst).toFinset)

noncomputable def bitChar (p : X) : Fix a (d.point v) →* Multiplicative (ZMod 2) :=
  (FreeGroup.lift (fun g : X => if g = p then Multiplicative.ofAdd (1 : ZMod 2) else 1)).comp basis.toMonoidHom

theorem bitChar_of (p z : X) :
    bitChar d v basis p (basis.symm (FreeGroup.of z)) =
      if z = p then Multiplicative.ofAdd (1 : ZMod 2) else 1 := by
  simp [bitChar]

theorem bitChar_kills [Fintype (Ports d v)] {p : X} (away : p ∉ incidentLetters d v gen basis)
    (i : Ports d v) : bitChar d v basis p (valueAtPort d v gen i) = 1 := by
  let f (g : X) : Multiplicative (ZMod 2) := if g = p then Multiplicative.ofAdd (1 : ZMod 2) else 1
  let w := basis (valueAtPort d v gen i)
  change FreeGroup.lift f w = 1
  rw [←spelled_value]
  change (w.toWord.map (lit f)).prod = 1
  apply List.prod_eq_one
  intro g hg
  obtain ⟨⟨z,s⟩,hz,rfl⟩ := List.mem_map.mp hg
  have unequal : z ≠ p := by
    intro eq
    apply away
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨(z,s),hz,eq⟩)⟩
  cases s <;> simp [lit,signed,f,unequal]

include span basis in
/-- Finite edge orbits and cyclic edge groups force each free vertex
stabilizer to have finite rank when the ambient group is finitely
generated. Every basis letter outside the finitely many incident
words gives a different character of the ambient group. -/
theorem finite_vertex_basis [Group.FG G] (no : NoInversion a) (finite : FiniteEdgeOrbits a) :
    Finite X := by
  classical
  let _ := finite_edge_classes finite
  let _ := Fintype.ofFinite (Ports d v)
  let S := incidentLetters d v gen basis
  let Z := Multiplicative (ZMod 2)
  let U := {p : X // p ∉ S}
  have extend (p : U) : ∃ ψ : G →* Z, ∀ x : Fix a (d.point v), ψ (x : G) = bitChar d v basis p.val x :=
    extend_vanishing_vertex d v gen span no _ (bitChar_kills d v gen basis p.property)
  choose ψ agrees using extend
  let _ : Finite (G →* Z) := finite_homs G Z
  have injection : Function.Injective ψ := by
    intro p q eq
    apply Subtype.ext
    by_contra diff
    let z := basis.symm (FreeGroup.of p.val)
    have conflict : bitChar d v basis p.val z = bitChar d v basis q.val z :=
      (agrees p z).symm.trans ((congrArg (fun ϕ : G →* Z => ϕ (z : G)) eq).trans (agrees q z))
    rw [show z = basis.symm (FreeGroup.of p.val) from rfl, bitChar_of, bitChar_of,
      ite_eq_left rfl, ite_eq_right diff] at conflict
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) conflict
  let _ : Finite ({p : X | p ∉ S} : Set X) := Finite.of_injective ψ injection
  have closed : (Set.univ : Set X) ⊆ (S : Set X) ∪ {p : X | p ∉ S} := by
    intro p _
    exact Classical.em (p ∈ S)
  have finiteAll := (S.finite_toSet.union (Set.toFinite {p : X | p ∉ S})).subset closed
  let _ : Finite (Set.univ : Set X) := finiteAll.to_subtype
  exact Finite.of_injective (fun p : X => (⟨p,Set.mem_univ p⟩ : (Set.univ : Set X)))
    (fun _ _ h => congrArg Subtype.val h)

#print axioms finite_vertex_basis
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
