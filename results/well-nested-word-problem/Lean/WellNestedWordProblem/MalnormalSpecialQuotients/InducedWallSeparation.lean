import WellNestedWordProblem.MalnormalSpecialQuotients.InducedLocalWallGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalCollarCrossings

/-! Local wall distances on the representative fibres control
finiteness and properness on every fibre of the induced families. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.Geometry.Walls
noncomputable section

variable {G V : Type} [Group G] [MulAction G V]
local notation "r" => (Quotient.out : Orbit G V → V)
local notation "H" => (fun i : Orbit G V=>MulAction.stabilizer G (Quotient.out i))

variable {W P : Orbit G V→Type}
variable [∀ i : Orbit G V,MulAction (MulAction.stabilizer G i.out) (W i)]
variable [∀ i : Orbit G V,MulAction (MulAction.stabilizer G i.out) (P i)]
variable (side : ∀ i,W i→P i→Bool)
variable (natural : ∀ i (h : MulAction.stabilizer G i.out) w p,side i (h • w) (h • p)=side i w p)

local notation "Wall" => (InducedFamily (G:=G) (Quotient.out : Orbit G V→V) W)
local notation "Site" => (InducedFamily (G:=G) (Quotient.out : Orbit G V→V) P)
local notation "projW" => (inducedFamilyVertex (G:=G) (Quotient.out : Orbit G V→V) W)
local notation "projP" => (inducedFamilyVertex (G:=G) (Quotient.out : Orbit G V→V) P)
local notation "Sign" => (inducedFamilySign (G:=G) (Quotient.out : Orbit G V→V) side)

local instance instMulActionInducedFamilyQuotientOrbitRelOut_wNMSQTInducedWallSeparation : MulAction G Wall := inducedFamilyAction (G:=G) r W
local instance instMulActionInducedFamilyQuotientOrbitRelOut_wNMSQTInducedWallSeparation_1 : MulAction G Site := inducedFamilyAction (G:=G) r P

def inducedSeparators (v : V) (x y : Site) :
    Set {w : Wall // projW w=v} :=
  {w | Sign w.val x≠Sign w.val y}

theorem induced_separators_at_representative (i : Orbit G V) (x y : P i) :
    (inducedFamilyAtRepresentative W i) '' physicalSeparators (side i) x y =
      inducedSeparators side (r i) (inducedFamilyBaseEmbedding P i x) (inducedFamilyBaseEmbedding P i y) := by
  let e := inducedFamilyAtRepresentative W i
  have read (w : W i) :
      e w∈inducedSeparators side (r i) (inducedFamilyBaseEmbedding P i x) (inducedFamilyBaseEmbedding P i y) ↔
        w∈physicalSeparators (side i) x y := by
    unfold inducedSeparators
    change Sign ⟨i,QuotientGroup.mk 1,w⟩ ⟨i,QuotientGroup.mk 1,x⟩ ≠
      Sign ⟨i,QuotientGroup.mk 1,w⟩ ⟨i,QuotientGroup.mk 1,y⟩ ↔ side i w x≠side i w y
    rw [induced_family_sign_in_one_position,induced_family_sign_in_one_position]
  ext z
  obtain ⟨w,rfl⟩ := e.surjective z
  change e w∈e '' physicalSeparators (side i) x y ↔
    e w∈inducedSeparators side (r i) (inducedFamilyBaseEmbedding P i x) (inducedFamilyBaseEmbedding P i y)
  rw [Set.mem_image_equiv,e.symm_apply_apply,read]

def translateInducedFiber (g : G) (v : V) : {w : Wall // projW w=v} ≃ {w : Wall // projW w=g • v} where
  toFun x := ⟨g • x.val,by rw [induced_family_vertex_moves (G:=G),x.property]⟩
  invFun x := ⟨g⁻¹ • x.val,by rw [induced_family_vertex_moves (G:=G),x.property,inv_smul_smul]⟩
  left_inv _ := Subtype.ext (inv_smul_smul ..)
  right_inv _ := Subtype.ext (smul_inv_smul ..)

include natural in
theorem translate_induced_separators (g : G) (v : V) (x y : Site) :
    (translateInducedFiber (W:=W) g v) '' inducedSeparators side v x y =
      inducedSeparators side (g • v) (g • x) (g • y) := by
  let e := translateInducedFiber (W:=W) g v
  ext z
  obtain ⟨w,rfl⟩ := e.surjective z
  have read (t : Site) : Sign (e w).val (g • t)=Sign w.val t :=
    induced_family_sign_moves r side natural g w.val t
  change e w∈e '' inducedSeparators side v x y ↔ e w∈inducedSeparators side (g • v) (g • x) (g • y)
  rw [Set.mem_image_equiv,e.symm_apply_apply]
  change Sign w.val x≠Sign w.val y ↔ Sign (e w).val (g • x)≠Sign (e w).val (g • y)
  rw [read,read]

include natural in
theorem induced_wall_separators_finite
    (localFinite : ∀ i (x y : P i),(physicalSeparators (side i) x y).Finite)
    (v : V) (x y : Site) (atX : projP x=v) (atY : projP y=v) :
    (inducedSeparators side v x y).Finite := by
  let g := vertexTransport G v
  let i := vertexClass G v
  have base (u : Site) (atU : projP u=v) : projP (g⁻¹ • u)=r i := by
    rw [induced_family_vertex_moves,atU]
    change g⁻¹ • v=r i
    exact (congrArg (g⁻¹ • ·) (vertex_transport_smul G v)).symm.trans (inv_smul_smul ..)
  obtain ⟨x₀,hx⟩ := (induced_family_over_representative P i _).mp (base x atX)
  obtain ⟨y₀,hy⟩ := (induced_family_over_representative P i _).mp (base y atY)
  have known : (inducedSeparators side (r i) (g⁻¹ • x) (g⁻¹ • y)).Finite := by
    rw [←hx,←hy,←induced_separators_at_representative side]
    exact (localFinite i x₀ y₀).image _
  have h := known.image (translateInducedFiber (W:=W) g (r i))
  rwa [translate_induced_separators side natural,smul_inv_smul,smul_inv_smul,vertex_transport_smul] at h

include natural in
theorem induced_wall_orbit_proper
    (localProper : ∀ i (x : P i) R,{h : H i | (physicalSeparators (side i) x (h • x)).ncard≤R}.Finite)
    (x : Site) (R : ℕ) :
    {g : G | projP (g • x)=projP x ∧ (inducedSeparators side (projP x) x (g • x)).ncard≤R}.Finite := by
  have baseFinite (i : Orbit G V) (x₀ : P i) :
      {g : G | projP (g • inducedFamilyBaseEmbedding P i x₀)=r i ∧
        (inducedSeparators side (r i) (inducedFamilyBaseEmbedding P i x₀)
          (g • inducedFamilyBaseEmbedding P i x₀)).ncard≤R}.Finite := by
    apply ((localProper i x₀ R).image (H i).subtype).subset
    rintro g ⟨fixed,near⟩
    have preserves : g • r i=r i := by
      rw [induced_family_vertex_moves] at fixed
      change g • projP (inducedFamilyBase r P i x₀)=r i at fixed
      rwa [induced_family_base_at_vertex] at fixed
    let h : H i := ⟨g,preserves⟩
    refine ⟨h,?_ ,rfl⟩
    change (physicalSeparators (side i) x₀ (h • x₀)).ncard≤R
    change (inducedSeparators side (r i) (inducedFamilyBase r P i x₀)
      (h.val • inducedFamilyBase r P i x₀)).ncard≤R at near
    rw [induced_family_base_moves] at near
    change (inducedSeparators side (r i) (inducedFamilyBaseEmbedding P i x₀)
      (inducedFamilyBaseEmbedding P i (h • x₀))).ncard≤R at near
    rw [←induced_separators_at_representative side,
      Set.ncard_image_of_injective _ (inducedFamilyAtRepresentative W i).injective] at near
    exact near
  obtain ⟨i,a,z,rfl⟩ := induced_family_move_from_representative P x
  let z₀ := inducedFamilyBaseEmbedding P i z
  have pz : projP z₀=r i := induced_family_base_at_vertex r P i z
  have changeBase : projP (a • z₀)=a • r i := by
    rw [induced_family_vertex_moves,pz]
  let twist (g : G) := a⁻¹*g*a
  have factor (g : G) : a • (twist g • z₀)=g • (a • z₀) := by
    rw [←mul_smul,←mul_smul]
    congr 1
    dsimp only [twist]
    group
  have img (g : G) : (inducedSeparators side (r i) z₀ (twist g • z₀)).ncard=
      (inducedSeparators side (a • r i) (a • z₀) (g • (a • z₀))).ncard := by
    have read := translate_induced_separators side natural a (r i) z₀ (twist g • z₀)
    rw [factor] at read
    rw [←read,Set.ncard_image_of_injective _ (translateInducedFiber (W:=W) a (r i)).injective]
  have inj : Function.Injective twist := by
    intro g h e
    exact (mul_left_cancel (mul_right_cancel e) : g=h)
  apply ((baseFinite i z).preimage inj.injOn).subset
  rintro g ⟨fixed,near⟩
  constructor
  · change projP (twist g • z₀)=r i
    apply (MulAction.injective a)
    change a • projP (twist g • z₀)=a • r i
    rw [←changeBase,←induced_family_vertex_moves,factor]
    exact fixed
  · change (inducedSeparators side (r i) z₀ (twist g • z₀)).ncard≤R
    rw [img,←changeBase]
    exact near

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.induced_wall_orbit_proper
