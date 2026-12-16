import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralChamberCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOrbitMetric

/-! The successive label covers have a common kernel and preserve
the developed coordinate set, including at arbitrary sheets. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V U Q R S : Type} {E : L → L → Prop} [Group Q] [Group R] [Group S]
variable (π : Artin E →* Q) (ρ : Artin E →* R) (τ : Artin E →* S)

abbrev tripleCover (X : Local E V) := finiteCover (finiteCover (finiteCover X π) ρ) τ
abbrev triplePeripheral {X : Local E V} (Z : Peripheral X) :=
  coverPeripheral τ (coverPeripheral ρ (coverPeripheral π Z))

def tripleSheet (g : Artin E) (x : U) : ((U × Q) × R) × S :=
  (((x,π g),ρ g),τ g)

def tripleFoot (x : U) : ((U × Q) × R) × S := (((x,1),1),1)

abbrev tripleKernel : Subgroup (Artin E) := ((π.prod ρ).prod τ).ker

theorem triple_path_from_foot {X : Local E V} {x y : V} {g : Artin E} (p : Path X x g y) :
    Path (tripleCover π ρ τ X) (tripleFoot (Q := Q) (R := R) (S := S) x) g (tripleSheet π ρ τ g y) := by
  have r := cover_path_from τ (cover_path_from ρ (cover_path_from π p 1) 1) 1
  simpa only [tripleCover,tripleFoot,tripleSheet,one_mul] using r

theorem triple_sites (X : Local E V) (x : ((V × Q) × R) × S) :
    sites (tripleCover π ρ τ X) x = sites X x.1.1.1 := by
  rcases x with ⟨⟨⟨x,q⟩,r⟩,s⟩
  rw [tripleCover,sites_finiteCover,sites_finiteCover,sites_finiteCover]

theorem triple_loops (X : Local E V) (x : ((V × Q) × R) × S) :
    loops (tripleCover π ρ τ X) x = loops X x.1.1.1 ⊓ tripleKernel π ρ τ := by
  rcases x with ⟨⟨⟨x,q⟩,r⟩,s⟩
  rw [tripleCover,cover_loops_at,cover_loops_at,cover_loops_at]
  ext g
  simp only [Subgroup.mem_inf,MonoidHom.mem_ker,MonoidHom.prod_apply,Prod.mk_eq_one, and_assoc]

variable {G : Type} [GroupLaw G] (X : Local E V) (o : V) (e : G ≃* loops X o)

abbrev tripleCoverSubgroup : Subgroup G := (tripleKernel π ρ τ).comap (inclusion X o e)

theorem triple_cover_finite_index [Finite Q] [Finite R] [Finite S] :
    (tripleCoverSubgroup π ρ τ X o e).FiniteIndex :=
  inferInstanceAs ((((π.prod ρ).prod τ).comp (inclusion X o e)).ker.FiniteIndex)

def tripleCoverEquiv :
    tripleCoverSubgroup π ρ τ X o e ≃*
      loops (tripleCover π ρ τ X) (tripleFoot (Q := Q) (R := R) (S := S) o) where
  toFun b := ⟨inclusion X o e b.val,by
    rw [triple_loops]
    exact ⟨(e b.val).property,b.property⟩⟩
  invFun h := by
    have both : h.val ∈ loops X o ⊓ tripleKernel π ρ τ := by
      have eq : loops (tripleCover π ρ τ X) (tripleFoot (Q := Q) (R := R) (S := S) o) =
          loops X o ⊓ tripleKernel π ρ τ :=
        triple_loops π ρ τ X (tripleFoot (Q := Q) (R := R) (S := S) o)
      exact eq ▸ h.property
    let g : loops X o := ⟨h.val,both.1⟩
    refine ⟨e.symm g,?_⟩
    change (e (e.symm g)).val ∈ tripleKernel π ρ τ
    rw [e.apply_symm_apply]
    exact both.2
  left_inv b := Subtype.ext (e.symm_apply_apply b.val)
  right_inv h := by
    apply Subtype.ext
    have begins : h.val ∈ loops X o := by
      have eq := triple_loops π ρ τ X (tripleFoot (Q := Q) (R := R) (S := S) o)
      have hit : h.val ∈ loops X o ⊓ tripleKernel π ρ τ := eq ▸ h.property
      exact hit.1
    let g : loops X o := ⟨h.val,begins⟩
    change (e (e.symm g)).val = g.val
    exact congrArg (fun w : loops X o => w.val) (e.apply_symm_apply g)
  map_mul' _ _ := Subtype.ext (map_mul (inclusion X o e) _ _)

theorem triple_equiv_inclusion (b : tripleCoverSubgroup π ρ τ X o e) :
    (tripleCoverEquiv π ρ τ X o e b).val = inclusion X o e b.val := rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.tripleCoverEquiv
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.triple_sites
