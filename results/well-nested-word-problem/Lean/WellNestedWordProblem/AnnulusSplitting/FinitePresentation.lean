import WellNestedWordProblem.AnnulusSplitting.MarkedPresentation
import WNGeometryOrdinaryIntegral
import Mathlib.GroupTheory.Presentation

/-! The labels of a simplicial presentation model satisfy exactly the
relations in the chosen finite presentation. -/

namespace WellNestedWordProblem.AnnulusSplitting.Presentation

open SimpleGraph WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.Electric.Combing (ordinaryWord)

variable {T G H : Type} [Group G] [Group H]

/-- The free-group elements represented by the list of signed relators. -/
def relatorSet (words : List (List (T × Bool))) : Set (FreeGroup T) :=
  ordinaryWord '' {w | w ∈ words}

theorem valid_of_kernel_eq (ev : T → G) (words : List (List (T × Bool)))
    (kernel : (FreeGroup.lift ev).ker = Subgroup.normalClosure (relatorSet words)) :
    ∀ w ∈ words, FreeGroup.lift ev (ordinaryWord w) = 1 := by
  intro w hw
  apply MonoidHom.mem_ker.mp
  rw [kernel]
  exact Subgroup.subset_normalClosure ⟨w, hw, rfl⟩

theorem exists_signed_presentation (G : Type) [Group G] [Group.IsFinitelyPresented G] :
    ∃ (n : ℕ) (ev : Fin n → G) (words : List (List (Fin n × Bool))),
      Function.Surjective (FreeGroup.lift ev) ∧
        (FreeGroup.lift ev).ker = Subgroup.normalClosure (relatorSet words) := by
  classical
  obtain ⟨n, P, finite⟩ := Group.Presentation.isFinitelyPresented_iff_exists_finite_presentation.mp
    (inferInstance : Group.IsFinitelyPresented G)
  choose spell hspell using (Geometry.OrdinaryIntegral.spelling_exists (T := Fin n))
  let words := finite.toFinset.toList.map spell
  have relations : relatorSet words = P.rel := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      rw [hspell]
      simpa using hq
    · intro hr
      exact ⟨spell r, List.mem_map.mpr ⟨r, by simpa using hr, rfl⟩, hspell r⟩
  exact ⟨n, P.val, words, P.lift_surjective, relations.symm ▸ P.ker_lift⟩

private theorem existsUnique_hom_iff_relators (ev : T → G) (words : List (List (T × Bool)))
    (surjective : Function.Surjective (FreeGroup.lift ev))
    (kernel : (FreeGroup.lift ev).ker = Subgroup.normalClosure (relatorSet words)) (label : T → H) :
    (∃! φ : G →* H, ∀ t, φ (ev t) = label t) ↔
      ∀ w ∈ words, FreeGroup.lift label (ordinaryWord w) = 1 := by
  let p := FreeGroup.lift ev
  let q := FreeGroup.lift label
  have comp_eq (φ : G →* H) (hφ : ∀ t, φ (ev t) = label t) : φ.comp p = q :=
    FreeGroup.ext_hom _ _ (fun t => by simpa [p, q] using hφ t)
  constructor
  · rintro ⟨φ, hφ, _⟩ w hw
    rw [← DFunLike.congr_fun (comp_eq φ hφ) (ordinaryWord w)]
    change φ (p (ordinaryWord w)) = 1
    rw [valid_of_kernel_eq ev words kernel w hw, map_one]
  · intro rels
    have le : p.ker ≤ q.ker := by
      rw [kernel]
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨w, hw, rfl⟩
      exact MonoidHom.mem_ker.mpr (rels w hw)
    let E := QuotientGroup.quotientKerEquivOfSurjective p surjective
    let f := QuotientGroup.lift p.ker q le
    let φ := f.comp E.symm.toMonoidHom
    have eval (w : FreeGroup T) : φ (p w) = q w := by
      have eq : E (QuotientGroup.mk w) = p w := QuotientGroup.kerLift_mk p w
      rw [← eq]
      change f (E.symm (E (QuotientGroup.mk w))) = q w
      rw [MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']
    refine ⟨φ, fun t => by simpa [p, q] using eval (FreeGroup.of t), ?_⟩
    intro ψ hψ
    ext g
    obtain ⟨w, rfl⟩ := surjective g
    exact (DFunLike.congr_fun (comp_eq ψ hψ) w).trans (eval w).symm

variable [DecidableEq T]

theorem marked_voltage_iff_relators (words : List (List (T × Bool))) (label : T → H) :
    (∃ W : Voltage (markedComplex words) H, ∀ {x y : Generators.Vertex T},
      (baseGraph (Generators.complex T)).Adj x y →
        W.value (old (attachingWalks words) x) (old (attachingWalks words) y) =
          (Generators.voltage label).value x y) ↔
      ∀ w ∈ words, FreeGroup.lift label (ordinaryWord w) = 1 := by
  rw [exists_extension_iff]
  constructor
  · intro closes w hw
    by_cases empty : w = []
    · simp [ordinaryWord, empty]
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hw
    let r : RelatorIndex words := ⟨⟨i, hi⟩, fun h => empty (eq.symm.trans h)⟩
    have close := closes r
    change walkValue (Generators.voltage label) (Generators.word words[i]) = 1 at close
    rwa [Generators.word_value, eq] at close
  · intro valid r
    change walkValue (Generators.voltage label) (Generators.word words[r.val]) = 1
    rw [Generators.word_value]
    exact valid _ (List.getElem_mem r.val.isLt)

/-- Extending labels from the generator loops is equivalent to assigning
those labels by a unique homomorphism from the presented group. -/
theorem marked_voltage_iff_hom (ev : T → G) (words : List (List (T × Bool)))
    (surjective : Function.Surjective (FreeGroup.lift ev))
    (kernel : (FreeGroup.lift ev).ker = Subgroup.normalClosure (relatorSet words)) (label : T → H) :
    (∃ W : Voltage (markedComplex words) H, ∀ {x y : Generators.Vertex T},
      (baseGraph (Generators.complex T)).Adj x y →
        W.value (old (attachingWalks words) x) (old (attachingWalks words) y) =
          (Generators.voltage label).value x y) ↔
      ∃! φ : G →* H, ∀ t, φ (ev t) = label t :=
  (marked_voltage_iff_relators words label).trans
    (existsUnique_hom_iff_relators ev words surjective kernel label).symm

/-- The labels of based edge loops realize every element of the target
group, including the letters of any other marking used for a Schreier graph. -/
theorem marked_loop_of_surjective (ev : T → G) (words : List (List (T × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift ev (ordinaryWord w) = 1)
    (surjective : Function.Surjective (FreeGroup.lift ev)) (g : G) :
    ∃ p : (baseGraph (markedComplex words)).Walk (markedRoot words) (markedRoot words),
      walkValue (markedVoltage ev words valid) p = g := by
  obtain ⟨w, rfl⟩ := surjective g
  obtain ⟨s, rfl⟩ := Geometry.OrdinaryIntegral.spelling_exists w
  refine ⟨(Generators.word s).map (oldGraphHom (attachingWalks words)), ?_⟩
  exact (walkValue_old (attachingWalks words) (markedVoltage ev words valid) (Generators.voltage ev)
    (fun _ => rfl) (Generators.word s)).trans (Generators.word_value ev s)

end WellNestedWordProblem.AnnulusSplitting.Presentation
