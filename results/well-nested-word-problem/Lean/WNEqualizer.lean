import WNConjugateOrbits
import Mathlib.GroupTheory.Coset.Defs

/-! Two maps with locally finite discrepancy agree on a finite-index subgroup,
provided the target has the well-nested word problem. -/
namespace WellNestedWordProblem.Equalizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {F G T : Type} [Group F] [Group G]

def delta (f g : F→*G) (x : F) : G := (f x)⁻¹*g x
def discrepancy (f g : F→*G) : Subgroup G := Subgroup.closure (Set.range (delta f g))

private theorem cocycle (f g : F→*G) (x y : F) :
    delta f g (x*y)=(f y)⁻¹*delta f g x*f y*delta f g y := by simp [delta,mul_assoc]

theorem normalizes (f g : F→*G) (y : F) :
    f y∈Subgroup.normalizer (discrepancy f g : Set G) := by
  let K := discrepancy f g
  have hd (w : F) : delta f g w∈K := Subgroup.subset_closure ⟨w,rfl⟩
  have right (v : F) (x : G) (hx : x∈K) : (f v)⁻¹*x*f v∈K := by
    let c := (MulAut.conj (f v)⁻¹).toMonoidHom
    have inc : K≤K.comap c := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨w,rfl⟩
      change (f v)⁻¹*delta f g w*((f v)⁻¹)⁻¹∈K
      simpa only [inv_inv,cocycle,mul_inv_cancel_right] using K.mul_mem (hd (w*v)) (K.inv_mem (hd v))
    simpa [c] using inc hx
  apply Subgroup.mem_normalizer_iff''.mpr
  intro x
  refine ⟨right y x,fun hx => ?_⟩
  simpa [mul_assoc] using right y⁻¹ _ hx

private theorem finite_index {f g : F→*G} (J : Subgroup G) [Finite J]
    (hd : ∀ x, delta f g x∈J) : (f.eqLocus g).FiniteIndex := by
  classical
  let A := f.eqLocus g
  let score (q : F⧸A) : J := ⟨delta f g q.out⁻¹,hd _⟩
  have _ : Finite (F⧸A) := Finite.of_injective score (by
    intro q r h
    let x := q.out
    let y := r.out
    have eq : f x*(g x)⁻¹=f y*(g y)⁻¹ := by
      simpa [score,x,y,delta] using congrArg Subtype.val h
    have equal : f (x⁻¹*y)=g (x⁻¹*y) := by
      have e := congrArg (fun z => (f x)⁻¹*z*g y) eq
      simpa [mul_assoc] using e.symm
    have rel : QuotientGroup.leftRel A x y := QuotientGroup.leftRel_apply.mpr equal
    exact q.out_eq.symm.trans ((Quotient.sound rel).trans r.out_eq))
  exact Subgroup.finiteIndex_of_finite_quotient

theorem finite_index_equalizer [Group.FG F] {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (f g : F→*G)
    (loc : ∀ J : Subgroup G, J≤discrepancy f g → J.FG → Finite J) : (f.eqLocus g).FiniteIndex := by
  classical
  obtain ⟨S,hS⟩ := Group.fg_def.mp (inferInstance : Group.FG F)
  let A := delta f g '' (S:Set F)
  let V := f '' (S:Set F)
  obtain ⟨J,finite,_,base,stable⟩ := WellNestedWordProblem.ConjugateOrbits.finite_invariant m wp (S.finite_toSet.image f)
    (S.finite_toSet.image (delta f g)) (discrepancy f g)
    (by rintro _ ⟨v,_,rfl⟩; exact normalizes f g v)
    (by rintro _ ⟨v,_,rfl⟩; exact Subgroup.subset_closure ⟨v,rfl⟩) loc
  have norm (y : F) : f y∈Subgroup.normalizer (J:Set G) := by
    apply stable
    change f y∈Subgroup.closure V
    rw [show Subgroup.closure V=(Subgroup.closure (S:Set F)).map f from (f.map_closure _).symm]
    exact ⟨y,hS ▸ Subgroup.mem_top _,rfl⟩
  apply finite_index J
  intro x
  have hx : x∈Subgroup.closure (S:Set F) := hS ▸ Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact base ⟨x,hx,rfl⟩
  | one => simpa [delta] using J.one_mem
  | mul x y _ _ hx hy =>
    rw [cocycle]; exact J.mul_mem ((Subgroup.mem_normalizer_iff''.mp (norm y) _).mp hx) hy
  | inv x _ hx =>
    have at_inv := J.inv_mem ((Subgroup.mem_normalizer_iff.mp (norm x) _).mp hx)
    simpa [delta,mul_assoc] using at_inv

#print axioms normalizes
#print axioms finite_index_equalizer
end WellNestedWordProblem.Equalizer
