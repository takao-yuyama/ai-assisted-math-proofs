import WNGeometryCubicalOrbits
import WNGeometryDualMedian

/-! Left translation acts by graph and cubical automorphisms, preserves
the principal component, and carries principal orientations to principal
orientations. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}
attribute [local instance] Electric.Combing.toGroup

theorem translate_principal (g x:G) : translateChoice g (principal seeds x)=principal seeds (g*x) := by
  apply Orientation.ext_chosen; ext U
  change (shifted g⁻¹ U∈orbits seeds ∧ (g⁻¹)⁻¹*x∈U) ↔ (U∈orbits seeds ∧ g*x∈U)
  rw [inv_inv]
  constructor
  · rintro ⟨old,h⟩; exact ⟨by simpa using shift_orbit seeds g old,h⟩
  · rintro ⟨old,h⟩; exact ⟨shift_orbit seeds g⁻¹ old,h⟩

theorem translate_edge (g:G) {u v:Orientation seeds} (e:(dualGraph seeds).Adj u v) :
    (dualGraph seeds).Adj (translateChoice g u) (translateChoice g v) := by
  obtain ⟨U,one,two⟩ := e
  have move {x y:Orientation seeds} {A:Set G} (h:x.chosen\y.chosen={A}) :
      (translateChoice g x).chosen\(translateChoice g y).chosen={shifted g A} := by
    ext V
    change (shifted g⁻¹ V∈x.chosen\y.chosen) ↔ V=shifted g A
    rw [h,Set.mem_singleton_iff]
    exact ⟨fun eq=>by simpa using congrArg (shifted g) eq,fun e=>by rw [e,shift_inv_shift]⟩
  exact ⟨shifted g U,move one,move two⟩

def graphTranslate (g:G) : (dualGraph seeds) →g (dualGraph seeds) where
  toFun := translateChoice g
  map_rel' := translate_edge g

theorem translate_reachable (g:G) {u v:Orientation seeds} (r:(dualGraph seeds).Reachable u v) :
    (dualGraph seeds).Reachable (translateChoice g u) (translateChoice g v) := ⟨r.some.map (graphTranslate g)⟩

theorem principal_reachable (disc:∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite) (x y:G) :
    (dualGraph seeds).Reachable (principal seeds x) (principal seeds y) := by
  have fin : ((principal seeds x).chosen\(principal seeds y).chosen).Finite :=
    (disc x y).subset (by rintro U ⟨⟨wall,h⟩,no⟩; exact ⟨wall,fun eq=>no ⟨wall,eq.mp h⟩⟩)
  exact ⟨(exact_walk _ _ fin).choose⟩

theorem principal_component_invariant (disc:∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite)
    (g:G) {v:Orientation seeds} (r:(dualGraph seeds).Reachable (principal seeds 1) v) :
    (dualGraph seeds).Reachable (principal seeds 1) (translateChoice g v) := by
  have t := translate_reachable g r
  rw [translate_principal,mul_one] at t
  exact (principal_reachable disc 1 g).trans t

open Classical in
private theorem image_side (g:G) (F:Finset (Set G)) (U:Set G) :
    U∈F.image (shifted g) ↔ shifted g⁻¹ U∈F := by
  classical
  constructor
  · intro h; obtain ⟨V,mem,rfl⟩ := Finset.mem_image.mp h; simpa using mem
  · intro h; exact Finset.mem_image.mpr ⟨_,h,shift_shift_inv ..⟩

open Classical in
private theorem flip_image (g:G) (v:Orientation seeds) (F:Finset (Set G)) (U:Set G) :
    flipChoice (translateChoice g v) (F.image (shifted g)) U ↔ flipChoice v F (shifted g⁻¹ U) := by
  unfold flipChoice
  rw [image_side,image_side,shifted_compl]; rfl

open Classical in
theorem translate_cube (g:G) {c:Finset (Orientation seeds)} (cube:IsDualCube c) :
    IsDualCube (c.image (translateChoice g)) := by
  classical
  obtain ⟨o,oc,F,valid,realize,all⟩ := cube
  refine ⟨translateChoice g o,Finset.mem_image_of_mem _ oc,F.image (shifted g),?_,?_,?_⟩
  · intro U h; exact valid _ ((image_side g F U).mp h)
  · intro T sub
    let S := T.image (shifted g⁻¹)
    have cover : S⊆F := by
      rintro U member; obtain ⟨V,h,rfl⟩ := Finset.mem_image.mp member
      exact (image_side g F V).mp (sub h)
    obtain ⟨u,uc,matchr⟩ := realize S cover
    have same : S.image (shifted g)=T := by
      ext U; rw [image_side,image_side]; simp
    refine ⟨translateChoice g u,Finset.mem_image_of_mem _ uc,?_⟩
    intro U
    change (shifted g⁻¹ U∈u.chosen) ↔ _
    rw [matchr,←same,flip_image]
  · intro v mem; obtain ⟨u,uc,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨S,sub,matchr⟩ := all u uc
    refine ⟨S.image (shifted g),Finset.image_mono _ sub,?_⟩
    intro U; change (shifted g⁻¹ U∈u.chosen) ↔ _
    rw [matchr,flip_image]

#print axioms translate_cube
end WellNestedWordProblem.Geometry.Walls
