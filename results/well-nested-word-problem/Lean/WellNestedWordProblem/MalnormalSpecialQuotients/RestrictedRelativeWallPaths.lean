import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralRelativeLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.RefinedEquivalence
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCutLocal
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralFrame
import WellNestedWordProblem.MalnormalSpecialQuotients.ProjectedRetractionTracks

/-! A restricted peripheral path reads in the cut determined by
the chosen ambient walls, irrespective of the source of the cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open scoped Pointwise
noncomputable section

variable {L V : Type} {E : L→L→Prop} (Y : Local E V)

def relativeCutLabelHom (F : Set (Hyperplane Y)) :
    Artin (LabelRestriction.graph (adj Y) (·∈F))→*Artin E :=
  (labelHom Y).comp (LabelRestriction.inclusion (adj Y) (·∈F))

variable {Y}

theorem relative_restricted_path_reads_in_cut (P : Peripheral Y) (F : Set (Hyperplane Y)) {u v : P.W}
    {g : Artin (LabelRestriction.graph (adj Y) (·∈F))}
    (p : Path (LabelRestriction.sublocal (·∈F) (relativeRefined P).Y) u g v) :
    Path (CutLocal.cut Y Fᶜ) ((relativeRefined P).vertex u) (relativeCutLabelHom Y F g)
      ((relativeRefined P).vertex v) := by
  induction p with
  | nil => simpa only [map_one] using Path.nil _
  | plus h _ edge ih =>
    obtain ⟨ed,read⟩ := (relativeRefined P).map_edge h.val edge
    have included : (CutLocal.cut Y Fᶜ).edge (DoubleDot.color Y h.val) _ _ :=
      ⟨ed,fun outside => outside (read.symm ▸ h.property)⟩
    simpa only [relativeCutLabelHom,MonoidHom.comp_apply,map_mul,LabelRestriction.inclusion_gen,labelHom_gen]
      using ih.plus (DoubleDot.color Y h.val) included
  | minus h _ edge ih =>
    obtain ⟨ed,read⟩ := (relativeRefined P).map_edge h.val edge
    have included : (CutLocal.cut Y Fᶜ).edge (DoubleDot.color Y h.val) _ _ :=
      ⟨ed,fun outside => outside (read.symm ▸ h.property)⟩
    simpa only [relativeCutLabelHom,MonoidHom.comp_apply,map_mul,map_inv,LabelRestriction.inclusion_gen,labelHom_gen]
      using ih.minus (DoubleDot.color Y h.val) included

theorem relative_restricted_loops_eq_bot_of_trivial_reading [Finite L] [Finite V]
    (P : Peripheral Y) (F : Set (Hyperplane Y)) (p : P.W)
    (zero : (loops (LabelRestriction.sublocal (·∈F) (relativeRefined P).Y) p).map
      (relativeCutLabelHom Y F)=⊥) :
    loops (LabelRestriction.sublocal (·∈F) (relativeRefined P).Y) p=⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have read : relativeCutLabelHom Y F g=1 := by
    have mem : relativeCutLabelHom Y F g∈(loops (LabelRestriction.sublocal (·∈F)
        (relativeRefined P).Y) p).map (relativeCutLabelHom Y F) := ⟨g,hg,rfl⟩
    exact Subgroup.mem_bot.mp (zero ▸ mem)
  have map_path := (relativeRefined P).map_path (LabelRestriction.extend_path (·∈F) (relativeRefined P).Y hg)
  have one := faithful_path Y map_path read
  exact LabelRestriction.injective (·∈F) (one.trans (map_one _).symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.relative_restricted_loops_eq_bot_of_trivial_reading
