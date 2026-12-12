import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-! Finite generation and finite presentation along the lower central series. -/

namespace NilpotentRegister

open scoped commutatorElement
open Subgroup

/-- The lower central series, indexed starting at the entire group. -/
abbrev lower (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries n

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem map_lower_of_surjective (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    (lower G n).map f = lower H n := by
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective f hf]

private theorem commutator_normalClosure_top (s t : Set G)
    (ht : Subgroup.closure t = ⊤) :
    ⁅Subgroup.normalClosure s, (⊤ : Subgroup G)⁆ =
      Subgroup.normalClosure ((fun p : G × G => ⁅p.1, p.2⁆) '' (s ×ˢ t)) := by
  let D := Subgroup.normalClosure ((fun p : G × G => ⁅p.1, p.2⁆) '' (s ×ˢ t))
  let f := QuotientGroup.mk' D
  have hf := QuotientGroup.mk'_surjective D
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · have hst (a : G) (ha : a ∈ s) (b : G) (hb : b ∈ t) : ⁅f a, f b⁆ = 1 := by
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_normalClosure ⟨(a, b), ⟨ha, hb⟩, rfl⟩)
    have hcenter : f '' s ⊆ Subgroup.center (G ⧸ D) := by
      rintro _ ⟨a, ha, rfl⟩
      have hle : Subgroup.closure (f '' t) ≤ Subgroup.centralizer {f a} := by
        apply (Subgroup.closure_le _).mpr
        rintro _ ⟨b, hb, rfl⟩
        exact Subgroup.mem_centralizer_iff_commutator_eq_one.mpr (by simpa using hst a ha b hb)
      rw [← MonoidHom.map_closure, ht, Subgroup.map_top_of_surjective f hf] at hle
      exact Subgroup.mem_center_iff.mpr fun b =>
        ((Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top b))) (f a) (by simp)).symm
    have hz : (Subgroup.normalClosure s).map f ≤ Subgroup.center (G ⧸ D) := by
      rw [Subgroup.map_normalClosure _ _ hf]
      exact Subgroup.normalClosure_le_normal hcenter
    change ⁅Subgroup.normalClosure s, (⊤ : Subgroup G)⁆ ≤ D
    rw [← QuotientGroup.ker_mk' D]
    change ⁅Subgroup.normalClosure s, (⊤ : Subgroup G)⁆ ≤ Subgroup.comap f ⊥
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective f hf]
    calc
      ⁅(Subgroup.normalClosure s).map f, ⊤⁆ ≤ ⁅Subgroup.center (G ⧸ D), ⊤⁆ :=
        Subgroup.commutator_mono_left hz
      _ = ⊥ := Subgroup.commutator_center_left _
  · rintro _ ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.subset_normalClosure ha) (Subgroup.mem_top b)

theorem lower_isFinitelyNormallyGenerated (G : Type*) [Group G] [Group.FG G] (n : ℕ) :
    (lower G n).IsFinitelyNormallyGenerated := by
  obtain ⟨t, ht, htf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  induction n with
  | zero => exact ⟨t, htf, by rw [← Subgroup.normalClosure_closure_eq_normalClosure, ht,
      Subgroup.normalClosure_eq_self]; rfl⟩
  | succ n ih =>
    obtain ⟨s, hsf, hs⟩ := ih
    refine ⟨(fun p : G × G => ⁅p.1, p.2⁆) '' (s ×ˢ t), (hsf.prod htf).image _, ?_⟩
    rw [← commutator_normalClosure_top s t ht, hs]
    rfl

theorem fg_of_isFinitelyNormallyGenerated_of_le_center {K : Subgroup G}
    (hfg : K.IsFinitelyNormallyGenerated) (hc : K ≤ Subgroup.center G) : K.FG := by
  obtain ⟨s, hs, rfl⟩ := hfg
  have hle : Subgroup.closure s ≤ Subgroup.center G := (Subgroup.closure_le _).mpr
    fun _ hx => hc (Subgroup.subset_normalClosure hx)
  let := Subgroup.normal_of_le_center hle
  exact (Subgroup.fg_iff _).mpr ⟨s, le_antisymm Subgroup.closure_le_normalClosure
    (Subgroup.normalClosure_le_normal Subgroup.subset_closure), hs⟩

private theorem fg_subgroup_of_commGroup {C : Type*} [CommGroup C] [Group.FG C]
    (S : Subgroup C) : S.FG := by
  let : Module.Finite ℤ (Additive C) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  apply (Subgroup.fg_iff_add_fg S).mpr
  rw [← AddSubgroup.toIntSubmodule_toAddSubgroup S.toAddSubgroup, ← Submodule.fg_iff_addSubgroup_fg]
  exact IsNoetherian.noetherian _

private theorem fg_of_fg_range_and_ker (f : G →* H) [Group.FG f.range] [Group.FG f.ker] :
    Group.FG G := by
  obtain ⟨s, hs, hsf⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg f.ker).mp inferInstance)
  obtain ⟨t, ht, htf⟩ := Group.fg_iff.mp (inferInstance : Group.FG f.range)
  let f' := f.rangeRestrict
  let u := Function.surjInv f.rangeRestrict_surjective '' t
  let K := Subgroup.closure (s ∪ u)
  have hker : f.ker ≤ K := by
    rw [← hs]
    exact Subgroup.closure_mono Set.subset_union_left
  have himg : K.map f' = ⊤ := by
    apply top_unique
    rw [← ht, Subgroup.closure_le]
    intro x hx
    refine ⟨Function.surjInv f.rangeRestrict_surjective x, Subgroup.subset_closure (Or.inr ?_), ?_⟩
    · exact ⟨x, hx, rfl⟩
    · exact Function.rightInverse_surjInv f.rangeRestrict_surjective x
  refine Group.fg_iff.mpr ⟨s ∪ u, (eq_top_iff' _).mpr (fun g => ?_), hsf.union (htf.image _)⟩
  obtain ⟨y, hy, hy'⟩ := Subgroup.mem_map.mp (show f' g ∈ K.map f' by rw [himg]; trivial)
  have he : y⁻¹ * g ∈ f.ker := by
    have heq : f y = f g := congrArg Subtype.val hy'
    simp [MonoidHom.mem_ker, heq]
  simpa using (K.mul_mem hy (hker he))

/-- Each subgroup of a finitely generated nilpotent group is finitely generated. -/
theorem fg_subgroup_of_isNilpotent (S : Subgroup G) [Group.FG G] [Group.IsNilpotent G] : S.FG := by
  have aux (n : ℕ) : ∀ {G : Type u} [Group G] [Group.FG G],
      lower G n = ⊥ → ∀ S : Subgroup G, S.FG := by
    induction n with
    | zero =>
      intro G _ _ h S
      exact (bot_unique (h ▸ le_top : S ≤ ⊥) : S = ⊥) ▸ Subgroup.FG.bot
    | succ n ih =>
      intro G _ _ hn S
      let C := lower G n
      have hcent : C ≤ Subgroup.center G :=
        Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hn
      have : Group.FG C := (Group.fg_iff_subgroup_fg C).mpr
        (fg_of_isFinitelyNormallyGenerated_of_le_center (lower_isFinitelyNormallyGenerated G n) hcent)
      let : CommGroup C :=
        { (inferInstance : Group C) with
          mul_comm := fun a b => Subtype.ext ((Subgroup.mem_center_iff.mp (hcent a.property)) b).symm }
      let f := QuotientGroup.mk' C
      have hq : lower (G ⧸ C) n = ⊥ := by
        rw [← map_lower_of_surjective f (QuotientGroup.mk'_surjective C)]
        change C.map (QuotientGroup.mk' C) = ⊥
        exact (Subgroup.map_eq_bot_iff C).mpr (QuotientGroup.ker_mk' C).ge
      let r := f.domRestrict S
      have : Group.FG r.range := (Group.fg_iff_subgroup_fg _).mpr (ih hq _)
      have hK : r.ker = C.subgroupOf S := by
        rw [MonoidHom.ker_domRestrict, QuotientGroup.ker_mk']
      have : Group.FG r.ker := by
        rw [hK]
        let e : (C.subgroupOf S) ≃* (S.subgroupOf C) :=
          { toFun := fun g => ⟨⟨g.1.val, g.property⟩, g.1.property⟩
            invFun := fun g => ⟨⟨g.1.val, g.property⟩, g.1.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl }
        let : Group.FG (S.subgroupOf C) := (Group.fg_iff_subgroup_fg _).mpr (fg_subgroup_of_commGroup _)
        exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
      exact (Group.fg_iff_subgroup_fg S).mp (fg_of_fg_range_and_ker r)
  exact aux (Group.nilpotencyClass G) Subgroup.lowerCentralSeries_nilpotencyClass S

/-- A finitely generated nilpotent group has a finite presentation. -/
theorem isFinitelyPresented_of_isNilpotent (G : Type*) [Group G] [Group.FG G]
    [Group.IsNilpotent G] : Group.IsFinitelyPresented G := by
  obtain ⟨A, _, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  let n := Group.nilpotencyClass G
  let F := FreeGroup A
  let C := lower F n
  have hC : C ≤ f.ker := by
    change lower F n ≤ Subgroup.comap f ⊥
    rw [← Subgroup.map_le_iff_le_comap, map_lower_of_surjective f hf]
    exact Subgroup.lowerCentralSeries_nilpotencyClass.le
  let q := QuotientGroup.mk' C
  let g := QuotientGroup.lift C f hC
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact ⟨q y, rfl⟩
  have : Group.IsNilpotent (F ⧸ C) := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n, by
    change lower (F ⧸ C) n = ⊥
    rw [← map_lower_of_surjective q (QuotientGroup.mk'_surjective C)]
    change C.map (QuotientGroup.mk' C) = ⊥
    exact (Subgroup.map_eq_bot_iff C).mpr (QuotientGroup.ker_mk' C).ge⟩
  have : Group.IsFinitelyPresented (F ⧸ C) :=
    Group.IsFinitelyPresented.quotient C (lower_isFinitelyNormallyGenerated F n)
  have : Group.FG g.ker := (Group.fg_iff_subgroup_fg _).mpr (fg_subgroup_of_isNilpotent _)
  exact Group.IsFinitelyPresented.of_surjective g hg (.of_FG _)

end NilpotentRegister
