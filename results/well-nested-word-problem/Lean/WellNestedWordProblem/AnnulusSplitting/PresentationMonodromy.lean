import WellNestedWordProblem.AnnulusSplitting.FinitePresentation

/-! The regular voltage cover and the monodromy of a geometric edge walk. -/

namespace WellNestedWordProblem.AnnulusSplitting.Presentation

open SimpleGraph WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

variable {V G : Type} [DecidableEq V] [Fintype V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G)

/-- Follow the straight edges of a walk in the geometric realization. -/
def walkPath {x y : V} (p : (baseGraph K).Walk x y) : Path (vertex K x) (vertex K y) :=
  match p with
  | .nil => Path.refl _
  | .cons e p => (edgePath e.2).trans (walkPath p)

theorem monodromy_walkPath {A : Type} [MulAction Gᵐᵒᵖ A] [TopologicalSpace A]
    [DiscreteTopology A] {x y : V} (p : (baseGraph K).Walk x y) (s : A) :
    v.isCoveringMap.monodromy (.mk (walkPath p)) (v.vertexFiber x s) =
      v.vertexFiber y (Voltage.rightAct (walkValue v p) s) := by
  induction p generalizing s with
  | nil =>
    rw [walkPath, Path.Homotopic.Quotient.mk_refl, v.isCoveringMap.monodromy_refl,
      walkValue_nil, Voltage.rightAct_one]
    rfl
  | cons e p ih =>
    rw [walkPath, Path.Homotopic.Quotient.mk_trans, v.isCoveringMap.monodromy_trans_apply,
      v.monodromy_edgePath e.2, ih, walkValue_cons, Voltage.rightAct_mul]

@[instance_reducible]
private def rightRegular : MulAction Gᵐᵒᵖ (ULift.{0} G) where
  smul g s := ⟨s.down * g.unop⟩
  one_smul s := by
    cases s
    change ULift.up (_ * 1) = ULift.up _
    rw [mul_one]
  mul_smul g h s := congrArg ULift.up (mul_assoc s.down h.unop g.unop).symm

@[instance_reducible]
private def regularTopology : TopologicalSpace (ULift.{0} G) := ⊥

attribute [local instance] rightRegular regularTopology
local instance instDiscreteTopologyULift_wNAnnulusPresentationMonodromy : DiscreteTopology (ULift.{0} G) := ⟨rfl⟩

/-- The fiber of the regular voltage cover is the group acting by right multiplication. -/
abbrev RegularCover := v.TotalSpace (A := ULift.{0} G)

abbrev regularProjection : RegularCover v → Carrier K := v.proj

private def leftMultiply (g : G) (s : ULift.{0} G) : ULift.{0} G :=
  ⟨g * s.down⟩

/-- Left multiplication on the fiber commutes with the right multiplication
in every transition function. -/
@[instance_reducible]
def deckAction : MulAction G (RegularCover v) where
  smul g p := ⟨p.1, leftMultiply g p.2⟩
  one_smul p := by
    rcases p with ⟨x, ⟨s⟩⟩
    change (⟨x, ULift.up (1 * s)⟩ : RegularCover v) = ⟨x, ULift.up s⟩
    rw [one_mul]
  mul_smul g h p := by
    change (⟨p.1, ULift.up ((g * h) * (p.2 : ULift.{0} G).down)⟩ : RegularCover v) =
      ⟨p.1, ULift.up (g * (h * (p.2 : ULift.{0} G).down))⟩
    rw [mul_assoc]

attribute [local instance] deckAction

private theorem chart_deck (i : V) (g : G) (x : RegularCover v) :
    ((v.core (A := ULift.{0} G)).localTriv i (g • x)).2 =
      leftMultiply g (((v.core (A := ULift.{0} G)).localTriv i x).2) :=
  congrArg ULift.up (mul_assoc _ _ _)

private theorem continuous_deck (g : G) : Continuous (fun x : RegularCover v => g • x) := by
  let Z := v.core (A := ULift.{0} G)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply (FiberBundle.continuousAt_totalSpace (ULift.{0} G) _).mpr
  refine ⟨Z.continuous_proj.continuousAt, ?_⟩
  change ContinuousAt (fun y => ((Z.localTriv (Z.indexAt x.1)) (g • y)).2) x
  have coord :
      (fun y : RegularCover v => (Z.localTriv (Z.indexAt x.1) (g • y)).2) =
      fun y => leftMultiply g (Z.localTriv (Z.indexAt x.1) y).2 :=
    funext (chart_deck v (Z.indexAt x.1) g)
  rw [coord]
  have chart := ((FiberBundle.continuousAt_totalSpace (ULift.{0} G) id).mp
    (continuousAt_id : ContinuousAt (id : RegularCover v → RegularCover v) x)).2
  exact (continuous_of_discreteTopology : Continuous (leftMultiply g)).continuousAt.comp chart

theorem regularProjection_isQuotientCoveringMap :
    IsQuotientCoveringMap (regularProjection v) G where
  toIsQuotientMap := (v.isCoveringMap (A := ULift.{0} G)).isQuotientMap
    (fun x => ⟨⟨x, ULift.up (1 : G)⟩, rfl⟩)
  continuous_const_smul := continuous_deck v
  apply_eq_iff_mem_orbit := by
    rintro ⟨x, s⟩ ⟨y, t⟩
    change x = y ↔ ∃ g : G, (⟨y, leftMultiply g t⟩ : RegularCover v) = ⟨x, s⟩
    constructor
    · rintro rfl
      refine ⟨(s : ULift.{0} G).down * (t : ULift.{0} G).down⁻¹, ?_⟩
      simp [leftMultiply, mul_assoc]; rfl
    · rintro ⟨g, eq⟩
      exact (congrArg (regularProjection v) eq).symm
  disjoint x := by
    let Z := v.core (A := ULift.{0} G)
    let e := Z.localTrivAt x.1
    let U := e.source ∩ e ⁻¹' (Set.univ ×ˢ {x.2})
    have openU : IsOpen U := e.toOpenPartialHomeomorph.isOpen_inter_preimage
      (isOpen_univ.prod (isOpen_discrete _))
    have xU : x ∈ U := ⟨Z.mk_mem_localTrivAt_source x.1 x.2, by
      change e x ∈ Set.univ ×ˢ {x.2}
      rw [Z.localTrivAt_apply]
      exact ⟨Set.mem_univ _, rfl⟩⟩
    refine ⟨U, openU.mem_nhds xU, ?_⟩
    rintro g ⟨y, ⟨z, hz, rfl⟩, hgz⟩
    have h₁ : (e z).2 = x.2 := hz.2.2
    have h₂ : (e (g • z)).2 = x.2 := hgz.2.2
    change ((Z.localTriv (Z.indexAt x.1)) (g • z)).2 = x.2 at h₂
    rw [chart_deck v] at h₂
    change leftMultiply g (e z).2 = x.2 at h₂
    have eq := congrArg ULift.down (h₂.trans h₁.symm)
    exact mul_right_cancel (eq.trans (one_mul _).symm)

/-- Mathlib composes loops from right to left, so the value of a geometric
loop gives a homomorphism to the opposite group. -/
def fundamentalGroupToGroup (b : V) : FundamentalGroup (Carrier K) (vertex K b) →* Gᵐᵒᵖ :=
  (regularProjection_isQuotientCoveringMap v).fundamentalGroupToMulOpposite (v.vertexFiber b (ULift.up (1 : G)))

theorem fundamentalGroupToGroup_walkPath {b : V} (p : (baseGraph K).Walk b b) :
    fundamentalGroupToGroup v b (.fromPath (.mk (walkPath p))) =
      MulOpposite.op (walkValue v p) := by
  rw [fundamentalGroupToGroup,
    (regularProjection_isQuotientCoveringMap v).fundamentalGroupToMulOpposite_apply_eq_Iff,
    monodromy_walkPath]
  change (⟨vertex K b, ULift.up (walkValue v p * 1)⟩ : RegularCover v) =
    ⟨vertex K b, ULift.up (1 * walkValue v p)⟩
  simp

theorem fundamentalGroupToGroup_surjective {b : V}
    (loops : ∀ g : G, ∃ p : (baseGraph K).Walk b b, walkValue v p = g) :
    Function.Surjective (fundamentalGroupToGroup v b) := by
  intro g
  obtain ⟨p, hp⟩ := loops g.unop
  exact ⟨.fromPath (.mk (walkPath p)), (fundamentalGroupToGroup_walkPath v p).trans
    (congrArg MulOpposite.op hp)⟩

theorem fundamentalGroupToGroup_ker (b : V) :
    (fundamentalGroupToGroup v b).ker =
      (FundamentalGroup.mapOfEq
        ⟨regularProjection v, (v.isCoveringMap (A := ULift.{0} G)).continuous⟩
        (x := (v.vertexFiber b (ULift.up (1 : G))).val) (y := vertex K b) rfl).range := by
  let cover := regularProjection_isQuotientCoveringMap v
  let e := v.vertexFiber b (ULift.up (1 : G))
  exact (cover.ker_fundamentalGroupToMulOpposite e).trans (cover.ker_monodromyPerm e)

theorem fundamentalGroupToGroup_injective [SimplyConnectedSpace (RegularCover v)] (b : V) :
    Function.Injective (fundamentalGroupToGroup v b) := by
  let cover := regularProjection_isQuotientCoveringMap v
  let e := v.vertexFiber b (ULift.up (1 : G))
  rw [← MonoidHom.ker_eq_bot_iff]
  change (cover.fundamentalGroupToMulOpposite e).ker = ⊥
  rw [cover.ker_fundamentalGroupToMulOpposite e, MonoidHom.ker_eq_bot_iff]
  exact cover.monodromyPerm_injective

section CyclicQuotient

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPresentationMonodromy (a : G) : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

private def toCoset (a : G) (s : ULift.{0} G) : Geometry.Schreier.Vertex a :=
  Geometry.Schreier.vertex a s.down

/-- Take the right coset of the regular sheet coordinate. -/
def regularToCoset (a : G) (x : RegularCover v) : CosetCover v a :=
  ⟨x.1, toCoset a x.2⟩

@[simp] theorem projection_regularToCoset (a : G) (x : RegularCover v) :
    projection v a (regularToCoset v a x) = regularProjection v x := rfl

private lemma chart_regularToCoset (a : G) (i : V) (x : RegularCover v) :
    (v.core (A := Geometry.Schreier.Vertex a)).localTriv i (regularToCoset v a x) =
      Prod.map id (toCoset a) ((v.core (A := ULift.{0} G)).localTriv i x) := rfl

theorem continuous_regularToCoset (a : G) : Continuous (regularToCoset v a) := by
  let Z := v.core (A := ULift.{0} G)
  let Q := v.core (A := Geometry.Schreier.Vertex a)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply (FiberBundle.continuousAt_totalSpace (Geometry.Schreier.Vertex a) _).mpr
  refine ⟨Z.continuous_proj.continuousAt, ?_⟩
  change ContinuousAt (fun y => (Q.localTriv (Q.indexAt x.1) (regularToCoset v a y)).2) x
  have eq :
      (fun y : RegularCover v => (Q.localTriv (Q.indexAt x.1) (regularToCoset v a y)).2) =
      fun y => toCoset a (Z.localTriv (Z.indexAt x.1) y).2 :=
    funext fun y => congrArg Prod.snd (chart_regularToCoset v a (Q.indexAt x.1) y)
  rw [eq]
  have chart := ((FiberBundle.continuousAt_totalSpace (ULift.{0} G) id).mp
    (continuousAt_id : ContinuousAt (id : RegularCover v → RegularCover v) x)).2
  exact (continuous_of_discreteTopology : Continuous (toCoset a)).continuousAt.comp chart

theorem isOpenMap_regularToCoset (a : G) : IsOpenMap (regularToCoset v a) := by
  let Z := v.core (A := ULift.{0} G)
  let Q := v.core (A := Geometry.Schreier.Vertex a)
  let imageCoordinate := Prod.map (id : Carrier K → Carrier K) (toCoset a)
  have openCoordinate : IsOpenMap imageCoordinate :=
    IsOpenMap.id.prodMap (fun _ _ => isOpen_discrete _)
  intro U openU
  have localOpen (i : V) :
      IsOpen (regularToCoset v a '' U ∩ (Q.localTriv i).source) := by
    let e := (Z.localTriv i).toOpenPartialHomeomorph
    let f := (Q.localTriv i).toOpenPartialHomeomorph
    have chart (x : RegularCover v) :
        f (regularToCoset v a x) = imageCoordinate (e x) :=
      chart_regularToCoset v a i x
    have target : imageCoordinate '' (e '' (U ∩ e.source)) ⊆ f.target := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [← chart]
      exact f.map_source hx.2
    have eq : regularToCoset v a '' U ∩ f.source =
        f.symm '' (imageCoordinate '' (e '' (U ∩ e.source))) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨_, ⟨_, ⟨x, ⟨hx, hy⟩, rfl⟩, rfl⟩, ?_⟩
        rw [← chart, f.left_inv hy]
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        have hy : regularToCoset v a x ∈ f.source := hx.2
        rw [← chart, f.left_inv hy]
        exact ⟨⟨x, hx.1, rfl⟩, hy⟩
    change IsOpen (regularToCoset v a '' U ∩ f.source)
    rw [eq]
    exact f.symm.isOpen_image_of_subset_source
      (openCoordinate _ (e.isOpen_image_of_subset_source (openU.inter e.open_source)
        Set.inter_subset_right)) target
  have eq : regularToCoset v a '' U =
      ⋃ i : V, regularToCoset v a '' U ∩ (Q.localTriv i).source := by
    ext y
    constructor
    · intro hy
      exact Set.mem_iUnion.mpr ⟨Q.indexAt y.1, hy, Q.mem_baseSet_at y.1⟩
    · intro hy
      obtain ⟨_, hi⟩ := Set.mem_iUnion.mp hy
      exact hi.1
  rw [eq]
  exact isOpen_iUnion localOpen

private theorem regularToCoset_surjective (a : G) : Function.Surjective (regularToCoset v a) := by
  rintro ⟨x, s⟩
  obtain ⟨g, hg⟩ := Quotient.exists_rep (s : Geometry.Schreier.Vertex a)
  exact ⟨⟨x, ULift.up g⟩, congrArg (fun t : Geometry.Schreier.Vertex a => (⟨x, t⟩ : CosetCover v a)) hg⟩

/-- The action of the cyclic subgroup is the restriction of the deck action. -/
@[instance_reducible]
def cyclicDeckAction (a : G) : MulAction (Subgroup.zpowers a) (RegularCover v) :=
  MulAction.compHom _ (Subgroup.zpowers a).subtype

attribute [local instance] cyclicDeckAction

private theorem project_zpow (a : G) (k : ℤ) :
    (letI := Geometry.Electric.Combing.toGroup G; a ^ k) = a ^ k :=
  congrArg (fun S : Group G => letI := S; a ^ k)
    (show Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) from Group.ext rfl)

/-- The coset cover is the topological quotient of the regular cover by
left multiplication by the cyclic subgroup. -/
theorem regularToCoset_isQuotientCoveringMap (a : G) :
    IsQuotientCoveringMap (regularToCoset v a) (Subgroup.zpowers a) where
  toIsQuotientMap := (isOpenMap_regularToCoset v a).isQuotientMap
    (continuous_regularToCoset v a) (regularToCoset_surjective v a)
  continuous_const_smul g := continuous_deck v g
  apply_eq_iff_mem_orbit := by
    rintro ⟨x, ⟨s⟩⟩ ⟨y, ⟨t⟩⟩
    change (⟨x, Geometry.Schreier.vertex a s⟩ : CosetCover v a) = ⟨y, Geometry.Schreier.vertex a t⟩ ↔
      ∃ g : Subgroup.zpowers a, (⟨y, ULift.up (g.val * t)⟩ : RegularCover v) = ⟨x, ULift.up s⟩
    constructor
    · intro eq
      have sameBase : x = y := congrArg (projection v a) eq
      subst y
      have sameSheet : Geometry.Schreier.vertex a t = Geometry.Schreier.vertex a s :=
        (congrArg (fun p : CosetCover v a => p.2) eq).symm
      obtain ⟨k, hk⟩ := (Geometry.Schreier.same_coset a t s).mp sameSheet
      have eqPow : s = a ^ k * t := hk.trans (congrArg (fun g : G => g * t) (project_zpow a k))
      exact ⟨⟨a ^ k, ⟨k, rfl⟩⟩, congrArg (fun g : G => (⟨x, ULift.up g⟩ : RegularCover v)) eqPow.symm⟩
    · rintro ⟨g, eq⟩
      have sameBase : y = x := congrArg (regularProjection v) eq
      subst y
      have sheet : g.val * t = s := congrArg (fun p : RegularCover v => (p.2 : ULift.{0} G).down) eq
      obtain ⟨k, hk⟩ := g.property
      have coeff : (letI := Geometry.Electric.Combing.toGroup G; a ^ k) = (g : G) :=
        (project_zpow a k).trans hk
      have sameSheet : Geometry.Schreier.vertex a t = Geometry.Schreier.vertex a s :=
        (Geometry.Schreier.same_coset a t s).mpr ⟨k, sheet.symm.trans (congrArg (fun r : G => r * t) coeff.symm)⟩
      exact congrArg (fun h : Geometry.Schreier.Vertex a => (⟨x, h⟩ : CosetCover v a)) sameSheet.symm
  disjoint x := by
    obtain ⟨U, hU, hd⟩ := (regularProjection_isQuotientCoveringMap v).disjoint x
    exact ⟨U, hU, fun g hg => Subtype.ext (hd g.val hg)⟩

end CyclicQuotient

theorem marked_fundamentalGroupToGroup_surjective {T : Type} [Fintype T] [DecidableEq T]
    (ev : T → G) (words : List (List (T × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift ev (Geometry.Electric.Combing.ordinaryWord w) = 1)
    (surjective : Function.Surjective (FreeGroup.lift ev)) :
    Function.Surjective (fundamentalGroupToGroup (markedVoltage ev words valid) (markedRoot words)) :=
  fundamentalGroupToGroup_surjective _ (marked_loop_of_surjective ev words valid surjective)

end

end WellNestedWordProblem.AnnulusSplitting.Presentation
