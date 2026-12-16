import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexDualGrading

/-! The side of a wall in a principal dual graph is convex.
The banks on the two sides are isometric by the single
choice change across the wall. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}

def orientedDualBank (U : Set A) : Set (Vertices seeds) :=
  {x | ∃ y : Vertices seeds, ∃ e : (dualGraph seeds).Adj x.val y.val, discardedHalfspace e=U}

def dualBankMate (U : Set A) (x : orientedDualBank (seeds:=seeds) U) : Vertices seeds :=
  x.property.choose

theorem dual_bank_mate_edge (U : Set A) (x : orientedDualBank (seeds:=seeds) U) :
    ∃ e : (dualGraph seeds).Adj x.val.val (dualBankMate U x).val, discardedHalfspace e=U :=
  x.property.choose_spec

theorem dual_bank_mate_unique (U : Set A) (x : orientedDualBank (seeds:=seeds) U) {y : Vertices seeds}
    (e : (dualGraph seeds).Adj x.val.val y.val) (read : discardedHalfspace e=U) :
    dualBankMate U x=y := by
  obtain ⟨f,hf⟩ := dual_bank_mate_edge U x
  apply Subtype.ext
  apply Orientation.ext_chosen
  ext V
  rw [chosen_after_discard f V,chosen_after_discard e V,hf,read]

theorem dual_bank_mate_in_opposite (U : Set A) (x : orientedDualBank (seeds:=seeds) U) :
    dualBankMate U x∈orientedDualBank Uᶜ := by
  obtain ⟨f,hf⟩ := dual_bank_mate_edge U x
  exact ⟨x.val,f.symm,by rw [discarded_of_reverse f,hf]⟩

def dualBanksEquiv (U : Set A) : orientedDualBank (seeds:=seeds) U ≃ orientedDualBank (seeds:=seeds) Uᶜ where
  toFun x := ⟨dualBankMate U x,dual_bank_mate_in_opposite U x⟩
  invFun y := ⟨dualBankMate Uᶜ y,by
    have member := dual_bank_mate_in_opposite Uᶜ y
    simpa only [compl_compl] using member⟩
  left_inv x := by
    obtain ⟨f,hf⟩ := dual_bank_mate_edge U x
    exact Subtype.ext (dual_bank_mate_unique Uᶜ _ f.symm (by rw [discarded_of_reverse f,hf]))
  right_inv y := by
    obtain ⟨f,hf⟩ := dual_bank_mate_edge Uᶜ y
    exact Subtype.ext (dual_bank_mate_unique U _ f.symm (by rw [discarded_of_reverse f,hf,compl_compl]))

theorem dual_bank_mates_isometric (U : Set A) (x y : orientedDualBank (seeds:=seeds) U) :
    (dualGraph seeds).dist (dualBankMate U x).val (dualBankMate U y).val =
      (dualGraph seeds).dist x.val.val y.val.val := by
  obtain ⟨e,he⟩ := dual_bank_mate_edge U x
  obtain ⟨f,hf⟩ := dual_bank_mate_edge U y
  have left : U∈x.val.val.chosen :=
    Eq.mp (congrArg (fun V : Set A=>V∈x.val.val.chosen) he) (discarded_mem_of_edge e).1
  have right : U∈y.val.val.chosen :=
    Eq.mp (congrArg (fun V : Set A=>V∈y.val.val.chosen) hf) (discarded_mem_of_edge f).1
  have other : Uᶜ∉x.val.val.chosen :=
    fun h=>(x.val.val.opposite U (x.val.val.contained left)).mp h left
  have eq : (dualBankMate U x).val.chosen \ (dualBankMate U y).val.chosen =
      x.val.val.chosen \ y.val.val.chosen := by
    ext V
    simp only [Set.mem_sdiff,chosen_after_discard e V,chosen_after_discard f V,he,hf]
    by_cases hU : V=U
    · subst V
      simp [left,right]
    by_cases hOpp : V=Uᶜ
    · subst V
      simp [other]
    simp [hU,hOpp]
  rw [distance_eq_walls _ _ (walk_bound ((dualBankMate U x).property.symm.trans (dualBankMate U y).property).some).1,
    distance_eq_walls _ _ (walk_bound (x.val.property.symm.trans y.val.property).some).1,eq]

private theorem dual_flip_with_compatible_side {x : Vertices seeds} {U : Set A} (chooseU : U∈x.val.chosen)
    (sideNonempty : Uᶜ.Nonempty)
    (meets : ∀ V∈x.val.chosen, V≠U → (V∩Uᶜ).Nonempty) :
    x∈orientedDualBank U := by
  classical
  have memU := x.val.contained chooseU
  have noU : Uᶜ∉x.val.chosen := fun h=>(x.val.opposite U memU).mp h chooseU
  have different : U≠Uᶜ := fun h=>noU (h ▸ chooseU)
  let select (V : Set A) := (V∈x.val.chosen ∧ V≠U) ∨ V=Uᶜ
  let y : Orientation seeds := {
    chosen := select
    contained := by
      rintro V (⟨h,_⟩|rfl)
      · exact x.val.contained h
      · exact closed_compl _ memU
    opposite := by
      intro V hv
      change select Vᶜ ↔ ¬ select V
      by_cases a : V=U
      · subst V
        simp [select,different]
      by_cases b : V=Uᶜ
      · subst V
        simp [select,different]
      have p : Vᶜ≠U := fun h=>b (by simpa using congrArg Compl.compl h)
      have q : Vᶜ≠Uᶜ := fun h=>a (by simpa using congrArg Compl.compl h)
      simp [select,a,b,p,q,x.val.opposite V hv]
    coherent := by
      rintro V (⟨hv,awayV⟩|rfl) W (⟨hw,awayW⟩|rfl)
      · exact x.val.coherent V hv W hw
      · exact meets V hv awayV
      · obtain ⟨z,inside,outside⟩ := meets W hw awayW
        exact ⟨z,outside,inside⟩
      · obtain ⟨z,inside⟩ := sideNonempty
        exact ⟨z,inside,inside⟩ }
  have flip : (dualGraph seeds).Adj x.val y := by
    refine ⟨U,?_,?_⟩
    · ext V
      change (V∈x.val.chosen ∧ ¬ select V) ↔ V=U
      by_cases eq : V=U
      · simp [eq,select,different,chooseU]
      · simp [eq,select];tauto
    · ext V
      change (select V ∧ V∉x.val.chosen) ↔ V=Uᶜ
      by_cases eq : V=Uᶜ
      · simp [eq,select,noU]
      · simp [eq,select];tauto
  have removed : discardedHalfspace flip=U := discarded_of_difference flip chooseU
    (by change ¬ select U; simp [select,different])
  exact ⟨⟨y,x.property.trans flip.reachable⟩,flip,removed⟩

theorem oriented_dual_bank_convex (U : Set A) :
    Convex (regionDistance (principal seeds 1)) (orientedDualBank (seeds:=seeds) U) := by
  intro a atA b atB x onLine
  have between : Between a.val x.val b.val :=
    ⟨a.property.symm.trans x.property,x.property.symm.trans b.property,onLine⟩
  obtain ⟨a',e,he⟩ := atA
  obtain ⟨b',f,hf⟩ := atB
  have chooseA : U∈a.val.chosen := he ▸ (discarded_mem_of_edge e).1
  have chooseB : U∈b.val.chosen := hf ▸ (discarded_mem_of_edge f).1
  have memU : U∈orbits seeds := a.val.contained chooseA
  have left : Uᶜ∈a'.val.chosen := (a'.val.opposite U memU).mpr (he ▸ (discarded_mem_of_edge e).2)
  have right : Uᶜ∈b'.val.chosen := (b'.val.opposite U memU).mpr (hf ▸ (discarded_mem_of_edge f).2)
  refine dual_flip_with_compatible_side (common_of_between between ⟨chooseA,chooseB⟩)
    (by obtain ⟨z,h,_⟩ := a'.val.coherent _ left _ left; exact ⟨z,h⟩) ?_
  intro V hV ne
  by_contra disjoint
  have blockedA : V∉a.val.chosen := fun choose=>disjoint
    (a'.val.coherent V ((chosen_after_discard e V).mpr (.inl ⟨choose,he.symm ▸ ne⟩)) _ left)
  have blockedB : V∉b.val.chosen := fun choose=>disjoint
    (b'.val.coherent V ((chosen_after_discard f V).mpr (.inl ⟨choose,hf.symm ▸ ne⟩)) _ right)
  have memV := x.val.contained hV
  exact (x.val.opposite V memV).mp (common_of_between between
    ⟨(a.val.opposite V memV).mpr blockedA,(b.val.opposite V memV).mpr blockedB⟩) hV

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.dual_bank_mates_isometric
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.oriented_dual_bank_convex
