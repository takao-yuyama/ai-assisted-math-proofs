import Mathlib.GroupTheory.Coprod.Basic
import WNBassProduct
import WNBassPartition
import WNBassCyclicAttachments

namespace WellNestedWordProblem.BassSerre.Partition
open Monoid

variable {I : Type} (M : I → Type) [∀ i, Group (M i)] (tag : I → Bool)
local notation "L" => Bucket M tag true
local notation "R" => Bucket M tag false

private def pairAt (i : I) : M i →* Coprod L R := by
  by_cases e : tag i = true
  · exact Coprod.inl.comp (CoprodI.of (M := fun j : Fiber tag true => M j.val) (i := ⟨i,e⟩))
  · exact Coprod.inr.comp (CoprodI.of (M := fun j : Fiber tag false => M j.val)
      (i := ⟨i,Bool.eq_false_iff.mpr e⟩))

private def binaryPack : Coprod L R →* CoprodI M :=
  Coprod.lift (lower M tag true) (lower M tag false)

private def binaryUnpack : CoprodI M →* Coprod L R :=
  CoprodI.lift (pairAt M tag)

private theorem unpack_left (i : Fiber tag true) (x : M i.val) :
    binaryUnpack M tag (CoprodI.of x) = Coprod.inl (CoprodI.of (i := i) x : L) := by
  simp [binaryUnpack,pairAt,i.property]

private theorem unpack_right (i : Fiber tag false) (x : M i.val) :
    binaryUnpack M tag (CoprodI.of x) = Coprod.inr (CoprodI.of (i := i) x : R) := by
  simp [binaryUnpack,pairAt,i.property]

/-- Collect the factors of an indexed free product into two factors
without changing the inclusion of any original factor. -/
def binaryRegroup : Coprod L R ≃* CoprodI M where
  toFun := binaryPack M tag
  invFun := binaryUnpack M tag
  left_inv := by
    have h : (binaryUnpack M tag).comp (binaryPack M tag) = MonoidHom.id _ := by
      apply Coprod.hom_ext
      · apply CoprodI.ext_hom
        intro i
        apply MonoidHom.ext
        intro x
        change binaryUnpack M tag (binaryPack M tag (Coprod.inl (CoprodI.of x))) = _
        rw [binaryPack,Coprod.lift_apply_inl,lower,CoprodI.lift_of,unpack_left M tag i]
        rfl
      · apply CoprodI.ext_hom
        intro i
        apply MonoidHom.ext
        intro x
        change binaryUnpack M tag (binaryPack M tag (Coprod.inr (CoprodI.of x))) = _
        rw [binaryPack,Coprod.lift_apply_inr,lower,CoprodI.lift_of,unpack_right M tag i]
        rfl
    exact DFunLike.congr_fun h
  right_inv := by
    have h : (binaryPack M tag).comp (binaryUnpack M tag) = MonoidHom.id _ := by
      apply CoprodI.ext_hom
      intro i
      apply MonoidHom.ext
      intro x
      change binaryPack M tag (binaryUnpack M tag (CoprodI.of x)) = CoprodI.of x
      cases hi : tag i
      · rw [unpack_right M tag ⟨i,hi⟩ x,binaryPack,Coprod.lift_apply_inr,lower,CoprodI.lift_of]
      · rw [unpack_left M tag ⟨i,hi⟩ x,binaryPack,Coprod.lift_apply_inl,lower,CoprodI.lift_of]
    exact DFunLike.congr_fun h
  map_mul' := (binaryPack M tag).map_mul

theorem factor_carried (i : I) (x : M i) :
    (binaryRegroup M tag).symm (CoprodI.of x) ∈ (Coprod.inl : L →* Coprod L R).range ∨
    (binaryRegroup M tag).symm (CoprodI.of x) ∈ (Coprod.inr : R →* Coprod L R).range := by
  change binaryUnpack M tag (CoprodI.of x) ∈ _ ∨ binaryUnpack M tag (CoprodI.of x) ∈ _
  cases hi : tag i
  · exact Or.inr ⟨_,(unpack_right M tag ⟨i,hi⟩ x).symm⟩
  · exact Or.inl ⟨_,(unpack_left M tag ⟨i,hi⟩ x).symm⟩

#print axioms factor_carried
end WellNestedWordProblem.BassSerre.Partition

namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree Monoid WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)

private theorem single_factor_on_top (d : Domain a) (no : NoInversion a) (free : EdgeFree a)
    (i : Index d) (single : ∀ j, j ≠ i → Subsingleton (Factor d j)) :
    Function.Surjective ((decomposition d no free).toMonoidHom.comp (CoprodI.of (i := i))) := by
  intro g
  obtain ⟨q,rfl⟩ := (decomposition d no free).surjective g
  have member : q ∈ (CoprodI.of (M := Factor d) (i := i)).range := by
    induction q using CoprodI.induction_on with
    | one => exact Subgroup.one_mem _
    | mul x y hx hy => exact Subgroup.mul_mem _ hx hy
    | of j x =>
      by_cases h : j = i
      · subst j
        exact ⟨x,rfl⟩
      · have unit : x = 1 := (single j h).elim _ _
        rw [unit,map_one]
        exact Subgroup.one_mem _
  obtain ⟨x,rfl⟩ := member
  exact ⟨x,rfl⟩

private theorem at_least_two (no : NoInversion a) (free : EdgeFree a)
    (nonabelian : ¬ IsMulCommutative G) (moves : ¬ ∃ v, ∀ g, a.act g v = v) :
    ∃ i j : Index d, i ≠ j ∧ Nontrivial (Factor d i) ∧ Nontrivial (Factor d j) := by
  classical
  have someFactor : ∃ i : Index d, Nontrivial (Factor d i) := by
    by_contra! only
    have gen : (⊥ : Subgroup G) = ⊤ := generates d ⊥ (fun q x => by
      have eq := (only (.inl q)).elim x 1
      rw [eq]
      exact Subgroup.one_mem _) (fun q out =>
        False.elim (not_subsingleton (Multiplicative ℤ) (only (.inr ⟨q,out⟩))))
    exact moves ⟨t.root,fun g => by
      have eq : g = 1 := (Subgroup.mem_bot).mp (gen ▸ Subgroup.mem_top g)
      rw [eq,act_one]⟩
  obtain ⟨i,hi⟩ := someFactor
  by_contra! all
  have only (j : Index d) (diff : j ≠ i) : Subsingleton (Factor d j) := all i j diff.symm hi
  have onto := single_factor_on_top d no free i only
  cases i with
  | inl q =>
    apply moves
    refine ⟨d.point q,fun g => ?_⟩
    obtain ⟨x,hx⟩ := onto g
    have e : (x : G) = g := (evaluates_vertex d q x).symm.trans hx
    exact e ▸ x.property
  | inr u =>
    apply nonabelian
    refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨p,rfl⟩ := onto x
    obtain ⟨q,rfl⟩ := onto y
    let f := (decomposition d no free).toMonoidHom.comp (CoprodI.of (i := Sum.inr u))
    rw [←f.map_mul,←f.map_mul,mul_comm p q]

include d in
/-- For a nonabelian group, a nontrivial tree action without inversions
and with trivial edge stabilizers gives a free product with two
nontrivial factors. The partition keeps all old vertex stabilizers
in conjugates of the two factors, hence also each marked element. -/
theorem relative_binary_product (no : NoInversion a) (free : EdgeFree a)
    (nonabelian : ¬ IsMulCommutative G) (moves : ¬ ∃ v, ∀ g, a.act g v = v)
    {J : Type} (mark : J → G) (elliptic : ∀ j, ∃ v, a.act (mark j) v = v) :
    ∃ (L R : Type) (_ : Group L) (_ : Group R) (_ : Nontrivial L) (_ : Nontrivial R),
      ∃ e : G ≃* Coprod L R, ∀ j, ∃ k : Coprod L R,
        k⁻¹ * e (mark j) * k ∈ Coprod.inl.range ∨ k⁻¹ * e (mark j) * k ∈ Coprod.inr.range := by
  classical
  obtain ⟨i,j,diff,hi,hj⟩ := at_least_two d no free nonabelian moves
  let tag (p : Index d) := decide (p = i)
  let plus : Partition.Fiber tag true := ⟨i,by simp [tag]⟩
  let minus : Partition.Fiber tag false := ⟨j,by simp [tag,diff.symm]⟩
  let M := Factor d
  let L := Partition.Bucket M tag true
  let R := Partition.Bucket M tag false
  have nl : Nontrivial L :=
    (CoprodI.of_injective (M := fun p : Partition.Fiber tag true => M p.val) plus).nontrivial
  have nr : Nontrivial R :=
    (CoprodI.of_injective (M := fun p : Partition.Fiber tag false => M p.val) minus).nontrivial
  let b := (Partition.binaryRegroup M tag).symm
  let f := (decomposition d no free).symm
  let e := f.trans b
  refine ⟨L,R,inferInstance,inferInstance,nl,nr,e,fun p => ?_⟩
  obtain ⟨v,fixed⟩ := elliptic p
  let q := orbitOf a v
  let x := toHome d v ⟨mark p,fixed⟩
  have eq : f ((coord d v)⁻¹ * mark p * coord d v) = vertexPart d q x := by
    apply (decomposition d no free).injective
    rw [MulEquiv.apply_symm_apply]
    change _ = evaluate d (vertexPart d q x)
    rw [evaluates_vertex]
    rfl
  refine ⟨e (coord d v),?_⟩
  have move : (e (coord d v))⁻¹ * e (mark p) * e (coord d v) = b (vertexPart d q x) := by
    rw [←map_inv,←map_mul,←map_mul]
    exact congrArg b eq
  rw [move]
  exact Partition.factor_carried M tag (.inl q) x

#print axioms relative_binary_product
end WellNestedWordProblem.BassSerre
