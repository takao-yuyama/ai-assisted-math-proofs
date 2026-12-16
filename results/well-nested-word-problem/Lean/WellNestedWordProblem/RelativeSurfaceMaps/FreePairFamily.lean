import WellNestedWordProblem.RelativeSurfaceMaps.RigidGroupPairImprovement
import WellNestedWordProblem.RelativeSurfaceMaps.DegreeComposition
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralCover
import WellNestedWordProblem.RelativeSurfaceMaps.CoverRank

/-! An admissible family of irreducible noncyclic free pairs can be
composed with a map of pairs and descended through a normal cover. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open Function WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open scoped BigOperators

noncomputable section

/-- A family of essential maps with irreducible source pairs of rank
at least two and a common total peripheral degree. -/
structure FreePairFamily {I G : Type} [Group G] (target : I → G) where
  Parts : Type
  [finiteParts : Fintype Parts]
  Alphabet : Parts → Type
  [finiteAlphabet : ∀ p, Fintype (Alphabet p)]
  [decidableAlphabet : ∀ p, DecidableEq (Alphabet p)]
  nontrivialAlphabet : ∀ p, Nontrivial (Alphabet p)
  Boundary : Parts → Type
  [finiteBoundary : ∀ p, Fintype (Boundary p)]
  rim : ∀ p, Boundary p → FreeGroup (Alphabet p)
  map : ∀ p, Hom target (rim p)
  irreducible : ∀ p, ¬ HasFreeSplitting (fun j => (rim p j).toWord)
  sheets : ℕ
  positive : 0 < sheets
  uniform : ∀ i, total (fun j : Σ p, Boundary p => (map j.1).port j.2)
    (fun j => (map j.1).degree j.2) i = sheets

attribute [instance] FreePairFamily.finiteParts FreePairFamily.finiteAlphabet
  FreePairFamily.decidableAlphabet FreePairFamily.finiteBoundary

variable {G H I J : Type} [Group G] [Group H] {a : I → G} {b : J → H}

def FreePairFamily.defect (S : FreePairFamily a) : ℤ :=
  ∑ p, ((Nat.card (S.Alphabet p) : ℤ) - 1)

def FreePairFamily.ofRigidCompetitor {d rank : ℕ} (W : RigidCompetitor a d rank)
    (many : ∀ p, Nontrivial (W.Alphabet p)) : FreePairFamily a where
  Parts := W.Components
  Alphabet := W.Alphabet
  nontrivialAlphabet := many
  Boundary := W.Boundary
  rim := W.rim
  map := W.map
  irreducible := W.irreducible
  sheets := d
  positive := W.positive
  uniform i := by
    classical
    let p (j : Σ x, W.Boundary x) := (W.map j.1).port j.2
    change total p (fun j => (W.map j.1).degree j.2) i = d
    rw [sum_over]
    calc
      (∑ j : Ends p i, (W.map j.val.1).degree j.val.2) =
          ∑ _ : Ends p i, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => W.degree_one j.val.1 j.val.2)
      _ = Nat.card (Ends p i) := by simp [Nat.card_eq_fintype_card]
      _ = d := W.uniform i

def FreePairFamily.post [Fintype J] (S : FreePairFamily b) (F : Hom a b)
    (n : ℕ) (pos : 0 < n) (mass : ∀ i, total F.port F.degree i = n) :
    FreePairFamily a where
  Parts := S.Parts
  Alphabet := S.Alphabet
  nontrivialAlphabet := S.nontrivialAlphabet
  Boundary := S.Boundary
  rim := S.rim
  map p := F.comp (S.map p)
  irreducible := S.irreducible
  sheets := n * S.sheets
  positive := Nat.mul_pos pos S.positive
  uniform i := by
    classical
    let p (j : Σ x, S.Boundary x) := (S.map j.1).port j.2
    let w (j : Σ x, S.Boundary x) := (S.map j.1).degree j.2
    change total (F.port ∘ p) (fun j => F.degree (p j) * w j) i = n * S.sheets
    rw [total_comp]
    have loads (j : J) : total p w j = S.sheets := S.uniform j
    simp_rw [loads]
    rw [← mass i, sum_over, sum_over, Finset.sum_mul]

theorem FreePairFamily.post_defect [Fintype J] (S : FreePairFamily b) (F : Hom a b)
    (n : ℕ) (pos : 0 < n) (mass : ∀ i, total F.port F.degree i = n) :
    (S.post F n pos mass).defect = S.defect := rfl

/-- The negative Euler characteristic of the normal cover is its
degree times that of the original free group. -/
theorem normal_cover_free_basis {X Q : Type} [Fintype X] [Group Q] [Fintype Q]
    (ambient : FreeGroup X ≃* G) (π : G →* Q) (onto : Surjective π) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : FreeGroup Y ≃* π.ker),
      (Nat.card Y : ℤ) - 1 = (Fintype.card Q : ℤ) * ((Nat.card X : ℤ) - 1) := by
  classical
  let γ := π.comp ambient.toMonoidHom
  obtain ⟨tree, root⟩ := exists_tree γ (onto.comp ambient.surjective)
  let iso : γ.ker ≃* π.ker :=
    { toFun g := ⟨ambient g.val, g.property⟩
      invFun g := ⟨ambient.symm g.val, by
        change π (ambient (ambient.symm g.val)) = 1
        rw [ambient.apply_symm_apply]
        exact g.property⟩
      left_inv g := Subtype.ext (ambient.symm_apply_apply g.val)
      right_inv g := Subtype.ext (ambient.apply_symm_apply g.val)
      map_mul' g h := Subtype.ext (ambient.map_mul g.val h.val) }
  exact ⟨Name γ tree, Fintype.ofFinite _, (basis γ tree root).trans iso,
    by simpa only [Nat.card_eq_fintype_card (α := X)] using cover_rank γ tree⟩

/-- Descend a strict competitor in a normal cover. The covering
factor multiplies the boundary degree and the old Euler characteristic
by the same amount. -/
theorem descend_rigid_competitor {Q : Type} [Group Q] [Fintype Q] [Fintype I]
    (π : G →* Q) (onto : Surjective π) {d old coverRank : ℕ}
    (χ : (coverRank : ℤ) - 1 = (Fintype.card Q : ℤ) * ((old : ℤ) - 1))
    (W : RigidCompetitor (Cover.rim π onto a) d coverRank)
    (many : ∀ p, Nontrivial (W.Alphabet p)) :
    ∃ S : FreePairFamily a, (S.sheets : ℤ) * ((old : ℤ) - 1) < S.defect := by
  classical
  let S := FreePairFamily.ofRigidCompetitor W many
  let F := Cover.map π onto a
  let T := S.post F (Fintype.card Q) Fintype.card_pos (Cover.sheets π onto a)
  refine ⟨T, ?_⟩
  have degree : T.sheets = Fintype.card Q * d := rfl
  have scaled : (T.sheets : ℤ) * ((old : ℤ) - 1) = (d : ℤ) * ((coverRank : ℤ) - 1) := by
    rw [degree, Nat.cast_mul, χ]
    ring
  rw [scaled]
  exact W.improves

end

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.normal_cover_free_basis
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.descend_rigid_competitor
