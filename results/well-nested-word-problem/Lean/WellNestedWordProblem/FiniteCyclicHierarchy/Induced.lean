import WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer

/-! Transport faces from a subgroup to a common ambient group. Equality
in the quotient records one simultaneous translation in the subgroup. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Induced

variable {G H X Y : Type} [Group G] [Group H] [MulAction H X]
variable (j : H →* G)

def setoid : Setoid (G × X) where
  r a b := ∃ h : H, a.1 * j h = b.1 ∧ a.2 = h • b.2
  iseqv :=
    ⟨fun a => ⟨1, by simp, (one_smul H a.2).symm⟩,
      by
        rintro a b ⟨h, hg, hx⟩
        refine ⟨h⁻¹, ?_, ?_⟩
        · rw [← hg, j.map_inv, mul_inv_cancel_right]
        · rw [hx, inv_smul_smul],
      by
        rintro a b c ⟨h, hg, hx⟩ ⟨k, kg, kx⟩
        refine ⟨h * k, ?_, ?_⟩
        · rw [j.map_mul, ← mul_assoc, hg, kg]
        · rw [mul_smul, ← kx, hx]⟩

abbrev Carrier := Quotient (setoid (X := X) j)

def mk (g : G) (x : X) : Carrier (X := X) j := Quotient.mk _ (g, x)

theorem mk_eq {a b : G} {x y : X} :
    mk j a x = mk j b y ↔ ∃ h : H, a * j h = b ∧ x = h • y := by
  exact ⟨fun h => @Quotient.exact _ (setoid j) (a, x) (b, y) h,
    fun h => @Quotient.sound _ (setoid j) (a, x) (b, y) h⟩

theorem shift (a : G) (h : H) (x : X) :
    mk j a (h • x) = mk j (a * j h) x :=
  (mk_eq j).mpr ⟨h, rfl, rfl⟩

@[elab_as_elim] theorem induction {p : Carrier (X := X) j → Prop}
    (f : ∀ g x, p (mk j g x)) (z : Carrier (X := X) j) : p z := by
  induction z using Quotient.inductionOn with
  | _ a => exact f a.1 a.2

theorem fixedCopy_inj (injective : Function.Injective j) (a : G) {x y : X}
    (eq : mk j a x = mk j a y) : x = y := by
  obtain ⟨h, hg, hx⟩ := (mk_eq j).mp eq
  have hj : j h = j 1 := mul_left_cancel (hg.trans (by simp))
  simpa only [injective hj, one_smul] using hx

instance action : MulAction G (Carrier (X := X) j) where
  smul g := by
    apply Quotient.map (fun a : G × X => (g * a.1, a.2))
    rintro a b ⟨h, hg, hx⟩
    exact ⟨h, by simp only [mul_assoc, hg], hx⟩
  one_smul := by
    intro z
    induction z using Induced.induction with
    | _ a x =>
      change mk j (1 * a) x = mk j a x
      rw [one_mul]
  mul_smul := by
    intro g h z
    induction z using Induced.induction with
    | _ a x =>
      change mk j ((g * h) * a) x = mk j (g * (h * a)) x
      rw [mul_assoc]

theorem smul_mk (g a : G) (x : X) : g • mk j a x = mk j (g * a) x := rfl

def map [MulAction H Y] (f : X → Y) (moves : ∀ h : H, ∀ x, f (h • x) = h • f x) :
    Carrier (X := X) j → Carrier (X := Y) j :=
  Quotient.map (fun a => (a.1, f a.2)) (by
    rintro a b ⟨h, hg, hx⟩
    exact ⟨h, hg, (congrArg f hx).trans (moves h b.2)⟩)

theorem map_mk [MulAction H Y] (f : X → Y) (moves : ∀ h : H, ∀ x, f (h • x) = h • f x)
    (a : G) (x : X) : map j f moves (mk j a x) = mk j a (f x) := rfl

section ChooseMarking

variable {I : Type} (rep : I → X)
variable (orbits : Function.Bijective (fun i => (⟦rep i⟧ : MulAction.orbitRel.Quotient H X)))
variable (free : ∀ h : H, ∀ x : X, h • x = x → h = 1)

include orbits free in
theorem marking_bijective : Function.Bijective (fun (a : G × I) => mk j a.1 (rep a.2)) := by
  constructor
  · rintro ⟨a, i⟩ ⟨b, k⟩ eq
    obtain ⟨h, hg, hx⟩ := (mk_eq j).mp eq
    have same : i = k := orbits.injective (Quotient.sound
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨h, hx.symm⟩)))
    subst k
    rw [free h (rep i) hx.symm, j.map_one, mul_one] at hg
    exact Prod.ext hg rfl
  · intro z
    induction z using Induced.induction with
    | _ a x =>
      obtain ⟨i, eq⟩ := orbits.surjective (⟦x⟧ : MulAction.orbitRel.Quotient H X)
      obtain ⟨h, moved⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
        (Quotient.exact eq.symm))
      exact ⟨(a * j h, i), (shift j a h (rep i)).symm.trans (congrArg (mk j a) moved)⟩

end ChooseMarking
end WellNestedWordProblem.FiniteCyclicHierarchy.Induced

namespace WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer

open WellNestedWordProblem.FiniteCyclicHierarchy.Induced (Carrier)
variable {G H X Y : Type} [Group G] [Group H] {K : Subgroup H} [MulAction H X]
variable [MulAction K Y] (F : FaceTransfer H K X Y) (j : H →* G)
variable (bijective : Function.Bijective F.image)

private noncomputable def lift : Y → F.eligible :=
  (Equiv.ofBijective F.image bijective).symm

theorem lift_image (x : F.eligible) : F.lift bijective (F.image x) = x :=
  (Equiv.ofBijective F.image bijective).symm_apply_apply x

private theorem lift_equivariant (k : K) (y : Y) :
    (F.lift bijective (k • y)).val = (k : H) • (F.lift bijective y).val := by
  have inv : F.image (F.lift bijective y) = y :=
    (Equiv.ofBijective F.image bijective).apply_symm_apply y
  calc
    _ = (F.lift bijective (F.image ⟨_, F.stays k _ (F.lift bijective y).property⟩)).val := by
      rw [F.equivariant, inv]
    _ = _ := by rw [F.lift_image]

noncomputable def inducedEmbedding : Carrier (X := Y) (j.comp K.subtype) → Carrier (X := X) j :=
  Quotient.lift (fun a : G × Y => Induced.mk j a.1 (F.lift bijective a.2).val) (by
    rintro a b ⟨k, gEq, yEq⟩
    exact (Induced.mk_eq j).mpr ⟨k.val, gEq, (congrArg (fun y => (F.lift bijective y).val) yEq).trans
      (F.lift_equivariant bijective k b.2)⟩)

theorem inducedEmbedding_mk (a : G) (x : F.eligible) :
    F.inducedEmbedding j bijective (Induced.mk (j.comp K.subtype) a (F.image x)) = Induced.mk j a x.val :=
  congrArg (fun u : F.eligible => Induced.mk j a u.val) (F.lift_image bijective x)

theorem inducedEmbedding_injective : Function.Injective (F.inducedEmbedding j bijective) := by
  intro x y eq
  induction x using Induced.induction with
  | _ a u =>
    induction y using Induced.induction with
    | _ b v =>
      let U := F.lift bijective u
      let V := F.lift bijective v
      change Induced.mk j a U.val = Induced.mk j b V.val at eq
      obtain ⟨h, gEq, xEq⟩ := (Induced.mk_eq j).mp eq
      let k : K := ⟨h, F.transport h V.val V.property (xEq ▸ U.property)⟩
      have move : F.image U = k • F.image V := by
        rw [← F.equivariant]
        exact congrArg F.image (Subtype.ext xEq)
      exact (Induced.mk_eq (j.comp K.subtype)).mpr ⟨k, gEq,
        ((Equiv.ofBijective F.image bijective).apply_symm_apply u).symm.trans
          (move.trans (congrArg (k • ·) ((Equiv.ofBijective F.image bijective).apply_symm_apply v)))⟩

theorem inducedEmbedding_surjective
    (covers : ∀ x : X, ∃ h : H, h • x ∈ F.eligible) :
    Function.Surjective (F.inducedEmbedding j bijective) := by
  intro z
  induction z using Induced.induction with
  | _ a x =>
    obtain ⟨h, hh⟩ := covers x
    let u : F.eligible := ⟨h • x, hh⟩
    refine ⟨Induced.mk (j.comp K.subtype) (a * (j h)⁻¹) (F.image u), ?_⟩
    rw [F.inducedEmbedding_mk]
    change Induced.mk j (a * (j h)⁻¹) (h • x) = Induced.mk j a x
    exact (Induced.shift j _ h x).trans (by rw [inv_mul_cancel_right])

theorem inducedEmbedding_smul (g : G) (z : Carrier (X := Y) (j.comp K.subtype)) :
    F.inducedEmbedding j bijective (g • z) = g • F.inducedEmbedding j bijective z := by
  induction z using Induced.induction with
  | _ a y => rfl

end WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.FaceTransfer.inducedEmbedding_injective
