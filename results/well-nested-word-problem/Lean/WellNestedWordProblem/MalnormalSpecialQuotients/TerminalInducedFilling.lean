import WellNestedWordProblem.MalnormalSpecialQuotients.TerminalCompatibleQuotient
import WellNestedWordProblem.MalnormalSpecialQuotients.TerminalRedImages
import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedHierarchyFilling

/-! The actual induced filling of a terminal stage is an attachment
quotient by its red kernels. Every surviving red factor is finite. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth FillingWords WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

theorem map_conjugated_subgroup {A B : Type} [Group A] [Group B] (f : A →* B)
    (H : Subgroup A) (g : A) :
    (H.map (MulAut.conj g).toMonoidHom).map f = (H.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map,Subgroup.map_map]
  congr 1
  ext h
  simp only [MonoidHom.comp_apply,MulAut.conj_apply,MulEquiv.coe_toMonoidHom,map_mul,map_inv]

private theorem translated_infinite_intersection {A B : Type} [Group A] [MulAction A B]
    (H : Subgroup A) (x : A) (s : B)
    (large : Infinite (MulAction.stabilizer A s ⊓ H.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup A)) :
    Infinite (MulAction.stabilizer A (x • s) ⊓ H : Subgroup A) := by
  let f (g : (MulAction.stabilizer A s ⊓ H.map (MulAut.conj x⁻¹).toMonoidHom : Subgroup A)) :
      (MulAction.stabilizer A (x • s) ⊓ H : Subgroup A) := ⟨x*g.val*x⁻¹,by
    constructor
    · have fixed : g.val • s = s := g.property.1
      change (x*g.val*x⁻¹) • (x • s) = x • s
      rw [mul_smul,mul_smul,inv_smul_smul,fixed]
    · obtain ⟨h,hH,read⟩ := g.property.2
      have exact_ : x*g.val*x⁻¹ = h := by
        change (MulAut.conj x⁻¹) h = g.val at read
        rw [←read,MulAut.conj_apply,inv_inv]
        group
      exact exact_.symm ▸ hH⟩
  exact Infinite.of_injective f
    (fun g h eq => Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val eq))))

variable {G L V I A : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I] [Group A]
variable {E : L → L → Prop} {X : Local E V} {o : V} {t : Mask X}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
local instance instFintypeHyperplane_wNMSQTTerminalInducedFilling : Fintype (Hyperplane X) := Fintype.ofFinite _

private abbrev Deck := End (Cube.Foot (X := X) (o,0))

variable (r : FreeGroupoid (Stage Z Finset.univ t))
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj r)
variable (π : Deck (X := X) (o := o) →* A)

omit [Fintype I] in
include geo sy ir in
private theorem terminal_local_images_finite
    (finite : ∀ i : ParityLabel e P, Finite ((π.comp (Cube.parityPeripheral o e P i).subtype).range))
    (j : Index (DoubleDot.Red Z)) :
    Finite (((π.comp (stageDeckHom Z r start)).comp (terminalLocalAt Z r j)).range) := by
  let _ := Cube.redLabelAction o e P
  let φ := stageDeckHom Z r start
  let f := π.comp φ
  let L := terminalLocalAt Z r j
  by_cases here : Frames.Seen r ((redToStage Z).obj (Frames.origin j))
  · obtain ⟨c,read⟩ := terminal_local_is_peripheral Z r e P p sy ir geo.frameLoops
      geo.peripheralConnected start j here
    obtain ⟨i,g,same⟩ := Cube.parity_coset_representatives o e P sy ir c
    have equivariant : MulAction.stabilizer (Deck (X := X) (o := o)) c =
        (Cube.parityPeripheral o e P i).map (MulAut.conj g).toMonoidHom := by
      rw [←same]
      exact MulAction.stabilizer_smul_eq_stabilizer_map_conj g (Cube.parityCoset o e P i)
    have eq : (f.comp L).range =
        ((Cube.parityPeripheral o e P i).map π).map (MulAut.conj (π g)).toMonoidHom := by
      change (π.comp (φ.comp L)).range = _
      rw [MonoidHom.range_comp,read,equivariant,map_conjugated_subgroup]
    rw [eq]
    let B := (Cube.parityPeripheral o e P i).map π
    have read_range : (π.comp (Cube.parityPeripheral o e P i).subtype).range = B := by
      rw [MonoidHom.range_comp,Subgroup.range_subtype]
    let _ : Finite B := (congrArg (fun H : Subgroup A => Finite H) read_range).mp (finite i)
    let h := (MulAut.conj (π g)).toMonoidHom
    exact Finite.of_surjective (h.subgroupMap B) (h.subgroupMap_surjective B)
  · have eq : (f.comp L).range = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      rintro _ ⟨h,rfl⟩
      change f (L h) = 1
      rw [show L h = 1 from terminal_local_unseen Z r j here h,map_one]
    rw [eq]
    infer_instance

include geo sy ir in
set_option maxHeartbeats 1600000 in
theorem terminal_induced_filling_models
    (N : (i : ParityLabel e P) → Subgroup (Cube.parityPeripheral o e P i))
    (finite : ∀ i : ParityLabel e P, Finite ((π.comp (Cube.parityPeripheral o e P i).subtype).range)) :
    letI := WNPlane.projectLaw (Deck (X := X) (o := o))
    let H := (stageDeckHom Z r start).range
    (π.subgroupMap H).ker = Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.inducedRelations (Cube.parityPeripheral o e P) N H) →
      let Q := ((π.comp (stageDeckHom Z r start)).range)
      (∃ K : Subgroup Q, K.Normal ∧ K.FiniteIndex ∧ IsFreeGroup K) ∧ VirtualFiniteSpecialModel Q := by
  let _ := WNPlane.projectLaw (Deck (X := X) (o := o))
  let _ := Cube.redLabelAction o e P
  let B := Cube.parityPeripheral o e P
  let φ := stageDeckHom Z r start
  let f := π.comp φ
  let H := φ.range
  let z := MonoidHom.ofInjective (f := φ)
    (stage_deck_injective Z (separated_overlap_faithful Z e P p geo sy ir) Finset.univ t r start)
  change (π.subgroupMap H).ker = Subgroup.normalClosure (CubicalGeometry.Depth.FillingWords.inducedRelations B N H) →
    (∃ K : Subgroup f.range, K.Normal ∧ K.FiniteIndex ∧ IsFreeGroup K) ∧ VirtualFiniteSpecialModel f.range
  intro compatible
  apply terminal_image_models Z r f (terminal_local_images_finite Z e P p geo sy ir r start π finite)
  refine le_antisymm ?_ (terminal_red_kernel_le Z r f)
  let S := CubicalGeometry.Depth.FillingWords.inducedRelations B N H
  have pull : f.ker = Subgroup.normalClosure (z ⁻¹' S) := by
    rw [Subgroup.comap_normalClosure S z,←compatible]
    ext a
    change f a = 1 ↔ π.subgroupMap H (z a) = 1
    exact (show (π.subgroupMap H (z a)).val = (1 : H.map π).val ↔ π.subgroupMap H (z a) = 1
      from Subtype.ext_iff.symm)
  rw [pull]
  apply Subgroup.normalClosure_le_normal
  intro a hit
  have killed : f a = 1 := show a ∈ f.ker from pull.symm ▸ Subgroup.subset_normalClosure hit
  obtain ⟨i,x,big,n,_,read⟩ := hit
  let c := x • Cube.parityCoset o e P i
  have large := translated_infinite_intersection H x (Cube.parityCoset o e P i) big
  obtain ⟨u,w,write_⟩ := infinite_stage_intersection_reaches_red Z e P p geo sy ir Finset.univ t r start c large
  let v := redStageAmbientLift Z c.label r start u
  have eq_slice : v = redRoutedSlice Z e P p c w := Subtype.ext write_
  have same : ((basedInclusion (peripheralSide Z c.label) r u).range).map φ =
      MulAction.stabilizer (Deck (X := X) (o := o)) c := by
    rw [red_stage_range_projects,show redStageAmbientLift Z c.label r start u = redRoutedSlice Z e P p c w from eq_slice]
    exact red_elevation_stabilizer_eq Z e P p sy ir geo.frameLoops geo.peripheralConnected c w
  have in_stab : φ a ∈ MulAction.stabilizer (Deck (X := X) (o := o)) c := by
    change φ a = x*n.val*x⁻¹ at read
    change φ a • (x • Cube.parityCoset o e P i) = x • Cube.parityCoset o e P i
    have fixed : n.val • Cube.parityCoset o e P i = Cube.parityCoset o e P i := n.property
    rw [read,mul_smul,mul_smul,inv_smul_smul,fixed]
  obtain ⟨b,hb,project⟩ := Subgroup.mem_map.mp (same.symm ▸ in_stab)
  have eq : b = a := z.injective (Subtype.ext project)
  subst b
  obtain ⟨j,g,co⟩ := terminal_red_slice_range Z r u
  rw [co] at hb
  obtain ⟨_,⟨k,rfl⟩,conjugate⟩ := hb
  let L := terminalLocalAt Z r j
  have read_a : g*(L k)*g⁻¹ = a := conjugate
  have image : (MulAut.conj (f g)) (f (L k)) = 1 := by
    rw [←killed,←read_a,MulAut.conj_apply,map_mul,map_mul,map_inv]
  have kill_k : k ∈ terminalLocalKernel Z r f j :=
    (MulAut.conj (f g)).injective (image.trans (map_one _).symm)
  exact read_a ▸ (inferInstance : (terminalRedKernel Z r f).Normal).conj_mem _
    (Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨j,Subgroup.mem_map.mpr ⟨k,kill_k,rfl⟩⟩)) g

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.terminal_induced_filling_models
