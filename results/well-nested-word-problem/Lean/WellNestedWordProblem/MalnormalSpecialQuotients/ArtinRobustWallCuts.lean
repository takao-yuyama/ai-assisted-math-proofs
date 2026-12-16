import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinDoubledWallSides
import WellNestedWordProblem.CubicalGeometry.RobustCollarCuts
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Uniform counts of nearby physical walls and of separators
give robust cuts in a long Artin geodesic segment. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped BigOperators
noncomputable section

variable {L : Type} {E : L→L→Prop}

def nativeArtinSupport (w : PhysicalWall E) : Set (Artin E) :=
  {x | (QuotientGroup.mk x : Index E w.1)=w.2 ∨
    (QuotientGroup.mk (x*(gen E w.1)⁻¹) : Index E w.1)=w.2}

theorem artin_unit_change_meets_wall_support
    (w : PhysicalWall E) (x y : Artin E) (step : (wordMetric E).d x y=1)
    (changed : nativeArtinSign w x≠nativeArtinSign w y) :
    x∈nativeArtinSupport w ∨ y∈nativeArtinSupport w := by
  obtain ⟨word,read,_,length⟩ := geodesic_word E x y
  have unit : word.length=1 := length.trans step
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp unit
  obtain ⟨a,s⟩ := d
  have next : x*letter E (a,s)=y := by simpa [cons_eval,nil_eval] using congrArg (x*·) read
  have hit := (native_artin_sign_changes_at_letter w x a s).mp (next.symm ▸ changed)
  subst w
  cases s
  · exact Or.inl (Or.inr rfl)
  · exact Or.inl (Or.inl rfl)

variable [Fintype L]

private def wallPool (x : Artin E) (R : ℕ) : Finset (PhysicalWall E) :=
  open Classical in ((Finset.univ : Finset L).product (finite_ball E (R+1)).toFinset).image
    (fun p=>⟨p.1,QuotientGroup.mk (x*p.2)⟩)

private theorem wall_near_artin_site_in_pool (x : Artin E) (R : ℕ) :
    wallNearSite (wordMetric E) nativeArtinSupport R x⊆(wallPool x R : Set (PhysicalWall E)) := by
  classical
  rintro ⟨a,c⟩ ⟨z,hz,close⟩
  have report (v : Artin E) (near : (wordMetric E).d x v≤R+1)
      (key : (QuotientGroup.mk v : Index E a)=c) :
      (⟨a,c⟩ : PhysicalWall E)∈(wallPool x R : Set (PhysicalWall E)) := by
    apply Finset.mem_image.mpr
    refine ⟨(a,x⁻¹*v),Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · exact (finite_ball E (R+1)).mem_toFinset.mpr near
    · exact congrArg (Sigma.mk a) (by rw [mul_inv_cancel_left,key])
  rcases hz with h|h
  · exact report z (close.trans (Nat.le_succ _)) h
  · have next : (wordMetric E).d z (z*(gen E a)⁻¹)=1 :=
      step_one E ⟨(a,false),rfl⟩
    exact report _ (((wordMetric E).triangle x z (z*(gen E a)⁻¹)).trans
      (Nat.add_le_add close next.le)) h

theorem native_artin_wall_supports_locally_finite (x : Artin E) (R : ℕ) :
    (wallNearSite (wordMetric E) nativeArtinSupport R x).Finite :=
  (wallPool x R).finite_toSet.subset (wall_near_artin_site_in_pool x R)

theorem uniformly_many_artin_walls_near_site (R : ℕ) :
    ∃ M : ℕ,∀ x : Artin E,(wallNearSite (wordMetric E) nativeArtinSupport R x).ncard≤M := by
  classical
  let ball := (finite_ball E (R+1)).toFinset
  refine ⟨Fintype.card L*ball.card,?_⟩
  intro x
  refine (Set.ncard_le_ncard (wall_near_artin_site_in_pool x R) (wallPool x R).finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp [ball])

theorem native_artin_separators_dominate_distance (ir : ∀ a,¬ E a a) (x y : Artin E) :
    (wordMetric E).d x y≤(physicalSeparators (nativeArtinSign (E:=E)) x y).ncard := by
  classical
  obtain ⟨word,read,short,length⟩ := geodesic_word E x y
  have atEnd : x*eval E word=y := by rw [read,mul_inv_cancel_left]
  choose F size separates using (fun a : L=>minimal_physical_crossing_enumeration E a (ir a) x word short)
  let split := (Finset.univ : Finset L).sigma F
  have sizeAll : split.card=word.length := by
    rw [Finset.card_sigma]
    simp only [size]
    have counted := Multiset.sum_count_eq_card (m:=(↑(word.map Prod.fst) : Multiset L))
      (s:=Finset.univ) (fun _ _=>Finset.mem_univ _)
    simpa using counted
  have contained : (split : Set (PhysicalWall E))⊆physicalSeparators (nativeArtinSign (E:=E)) x y := by
    rintro ⟨a,c⟩ entry
    have atF : c∈F a := (Finset.mem_sigma.mp entry).2
    have different := separates a c atF
    change physicalSide E a c x≠physicalSide E a c y
    rwa [atEnd] at different
  rw [←length,←sizeAll,←Set.ncard_coe_finset]
  exact Set.ncard_le_ncard contained (finitely_many_native_artin_separators x y)

theorem robust_native_artin_cut (ir : ∀ a,¬ E a a) (geo : Geodesic (wordMetric E)) :
    ∀ R,∃ L,∀ x y : Artin E,L<(wordMetric E).d x y →
      ∃ w : PhysicalWall E,
        w∉wallNearSite (wordMetric E) nativeArtinSupport R x ∧
        w∉wallNearSite (wordMetric E) nativeArtinSupport R y ∧
        ∀ x' y',(wordMetric E).d x x'≤R → (wordMetric E).d y y'≤R →
          nativeArtinSign w x'≠nativeArtinSign w y' := by
  intro R
  obtain ⟨M,match_⟩ := robust_horizontal_cut (nativeArtinSign (E:=E)) nativeArtinSupport geo Set.univ
    artin_unit_change_meets_wall_support native_artin_wall_supports_locally_finite uniformly_many_artin_walls_near_site
    (fun m=>⟨m,fun x y h=>by simpa using h.trans_le (native_artin_separators_dominate_distance ir x y)⟩) R
  refine ⟨M,?_⟩
  intro x y long
  obtain ⟨w,_,first,last,safe⟩ := match_ x y long
  exact ⟨w,first,last,safe⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.robust_native_artin_cut
