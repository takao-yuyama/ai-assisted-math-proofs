import WellNestedWordProblem.MalnormalSpecialQuotients.RestrictedRelativeWallPaths
import WellNestedWordProblem.MalnormalSpecialQuotients.TrivialCoarseWallProjection
import WellNestedWordProblem.MalnormalSpecialQuotients.ProjectedRetractionTracks

/-! Projected loop triviality passes to the wall-labelled model of
an actual peripheral elevation and hence to its canonical retraction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open scoped Pointwise
noncomputable section

variable {L V Q : Type} [Finite V] [Group Q] {E : L→L→Prop} {X : Local E V}

omit [Finite V] in
theorem relative_peripheral_path_original (P : Peripheral X) {u v : P.W} {g : Artin (adj X)}
    (p : Path (relativeRefined P).Y u g v) : Path P.Y u (labelHom X g) v := by
  induction p with
  | nil => simpa only [map_one] using (Path.nil (X := P.Y) _)
  | plus a _ ed ih =>
    simpa only [map_mul,labelHom_gen] using ih.plus (DoubleDot.color X a) ed.choose
  | minus a _ ed ih =>
    simpa only [map_mul,map_inv,labelHom_gen] using ih.minus (DoubleDot.color X a) ed.choose

section
variable (X) (o : V) (ρ : Artin E→*Q)
variable (P : Peripheral X) (F : Set (Hyperplane (finiteCover X ρ)))

private abbrev FiniteModel := finiteCover X ρ
private abbrev Elevated := coverPeripheral ρ P
private abbrev Relabelled := relativeRefined (Elevated X ρ P)
private abbrev Keep : Hyperplane (FiniteModel X ρ)→Prop := (· ∈ F)

private abbrev readFiniteLabels := relativeCutLabelHom (FiniteModel X ρ) F

/-- Apply the wall projection estimate to the actual wall-labelled
elevation of a peripheral local model. -/
theorem finite_elevation_has_no_restricted_loops [Finite L] [Finite Q] (A : Set (sites X o)) (x : sites X o)
    (p : P.W) (base : P.vertex p=proj X o x)
    (stays : ∀ g∈loops P.Y p, ∃ y∈A, y.val=x.val*g)
    (trivial : ∀ H : Subgroup (Artin E),
      (∀ g∈H, (∃ y∈A, y.val=x.val*g) ∧
        Path (CutLocal.cut (FiniteModel X ρ) Fᶜ)
          (voltagePoint X o ρ x) g (voltagePoint X o ρ x)) → H=⊥) :
    loops (LabelRestriction.sublocal (Keep X ρ F) (Relabelled X ρ P).Y) (p,ρ x.val)=⊥ := by
  let v : (Relabelled X ρ P).W := (p,ρ x.val)
  let Z := Relabelled X ρ P
  let S := loops (LabelRestriction.sublocal (Keep X ρ F) Z.Y) v
  let H := S.map (readFiniteLabels X ρ F)
  have atBase : Z.vertex v=voltagePoint X o ρ x := Prod.ext base rfl
  have eq : H=⊥ := trivial H (by
    intro g hg
    obtain ⟨w,read,rfl⟩ := hg
    have restricted := relative_restricted_path_reads_in_cut (Elevated X ρ P) F read
    rw [atBase] at restricted
    have source := LabelRestriction.extend_path (Keep X ρ F) Z.Y read
    have original := relative_peripheral_path_original (Elevated X ρ P) source
    have originalLoop : readFiniteLabels X ρ F w∈loops P.Y p :=
      (transfer P.Y ρ original).1
    exact ⟨stays _ originalLoop,restricted⟩)
  exact relative_restricted_loops_eq_bot_of_trivial_reading (Elevated X ρ P) F v eq

end
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_elevation_has_no_restricted_loops
