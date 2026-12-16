import WellNestedWordProblem.CubicalGeometry.CoarsenedWallParity

/-! Wall parity is natural even when translation reverses primitive
sides. The two halfspaces of a parity class therefore form a
well-defined group action, with basepoint change encoded by parity. -/
namespace WellNestedWordProblem.Geometry.Walls

noncomputable section

variable {G C W V : Type} [Group G] [MulAction G C] [MulAction G W] [MulAction G V]
variable (classify : W→C) (side : W→V→Bool)
variable (map_class : ∀ (g : G) w,classify (g • w)=g • classify w)
variable (map_change : ∀ (g : G) w x y,side (g • w) (g • x)≠side (g • w) (g • y) ↔ side w x≠side w y)

include map_class map_change in
theorem class_separators_translate (g : G) (c : C) (x y : V) :
    classSeparator classify side (g • c) (g • x) (g • y)=
      (fun w : W => g • w) '' classSeparator classify side c x y := by
  ext w
  constructor
  · intro mem
    obtain ⟨v,rfl⟩ := (MulAction.bijective g : Function.Bijective (fun w : W => g • w)).2 w
    have same : g • classify v=g • c := (map_class g v).symm.trans mem.1
    exact ⟨v,⟨(MulAction.injective g) same,(map_change g v x y).mp mem.2⟩,rfl⟩
  · rintro ⟨v,mem,rfl⟩
    exact ⟨(map_class g v).trans (congrArg (g • ·) mem.1),(map_change g v x y).mpr mem.2⟩

include map_class map_change in
theorem class_parity_translate (g : G) (c : C) (x y : V) :
    classParity classify side (g • c) (g • x) (g • y)=classParity classify side c x y := by
  unfold classParity
  rw [class_separators_translate classify side map_class map_change,
    Set.ncard_image_of_injective _ (MulAction.injective g)]

variable (finite : ∀ x y,(physicalSeparators side x y).Finite)

def parityHalfspace (o : V) (h : C×ZMod 2) : Set V :=
  {x | classParity classify side h.1 o x=h.2}

include map_class map_change finite in
@[instance_reducible] def paritySideAction (o : V) : MulAction G (C×ZMod 2) where
  smul g h := (g • h.1,classParity classify side (g • h.1) o (g • o)+h.2)
  one_smul h := by
    rcases h with ⟨c,b⟩
    change ((1:G) • c,classParity classify side ((1:G) • c) o ((1:G) • o)+b)=(c,b)
    simp [class_parity_refl]
  mul_smul g k h := by
    change ((g*k) • h.1,classParity classify side ((g*k) • h.1) o ((g*k) • o)+h.2)=
      (g • k • h.1,classParity classify side (g • k • h.1) o (g • o)+
        (classParity classify side (k • h.1) o (k • o)+h.2))
    simp only [mul_smul]
    apply congrArg (Prod.mk (g • k • h.1))
    rw [class_parity_triangle classify side finite _ o (g • o) (g • k • o),
      class_parity_translate classify side map_class map_change,add_assoc]

include map_class map_change finite in
theorem parity_halfspace_translate (o : V) (g : G) (h : C×ZMod 2) (x : V) :
    g • x∈parityHalfspace classify side o ((paritySideAction classify side map_class map_change finite o).smul g h) ↔
      x∈parityHalfspace classify side o h := by
  change classParity classify side (g • h.1) o (g • x)=
    classParity classify side (g • h.1) o (g • o)+h.2 ↔ classParity classify side h.1 o x=h.2
  rw [class_parity_triangle classify side finite _ o (g • o) (g • x),
    class_parity_translate classify side map_class map_change,add_right_inj]

omit [Group G] [MulAction G C] [MulAction G W] [MulAction G V] in
theorem parity_changed_class_support (x y : V) :
    {c | classParity classify side c x y≠0}⊆classify '' physicalSeparators side x y := by
  intro c changes
  by_contra missing
  have empty : classSeparator classify side c x y=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w mem
    exact missing ⟨w,mem.2,mem.1⟩
  exact changes (by simp [classParity,empty])

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.parity_halfspace_translate
