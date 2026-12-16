import WNBassCyclicAttachments
import Mathlib.GroupTheory.CoprodI

namespace WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open Monoid CoprodI
attribute [local instance] WNPlane.projectInstance
noncomputable section

variable {I : Type} [DecidableEq I] (M : I → Type) [∀ i, Group (M i)]
local instance factorDecidable (i : I) : DecidableEq (M i) := Classical.decEq _

abbrev Tip (i : I) := {w : CoprodI.Word M // w.fstIdx ≠ some i}
abbrev Vertex := CoprodI.Word M ⊕ ((i : I) × Tip M i)
local notation "H" => CoprodI M

private def tailAt (i : I) (w : CoprodI.Word M) : Tip M i :=
  ⟨(Word.equivPair i w).tail,(Word.equivPair i w).fstIdx_ne⟩

private def baseTip (i : I) : Tip M i :=
  ⟨Word.empty,by simp [Word.fstIdx]⟩

def tip (i : I) : Vertex M := .inr ⟨i,baseTip M i⟩

private theorem tail_outside {i : I} {w : CoprodI.Word M} (h : w.fstIdx ≠ some i) :
    (tailAt M i w).val = w := congrArg Word.Pair.tail (Word.equivPair_eq_of_fstIdx_ne h)

private theorem tail_cons {i : I} (x : M i) (w : CoprodI.Word M) (h : w.fstIdx ≠ some i)
    (ne : x ≠ 1) : (tailAt M i (Word.cons x w h ne)).val = w := by
  have eq : (Word.equivPair i).symm (⟨x,w,h⟩ : Word.Pair M i) = Word.cons x w h ne := by
    rw [Word.equivPair_symm,Word.rcons,dite_eq_right ne]
  exact congrArg Word.Pair.tail ((Word.equivPair i).symm_apply_eq.mp eq).symm

private def height : Vertex M → ℕ
  | .inl w => 2 * w.toList.length
  | .inr ⟨_,u⟩ => 2 * u.val.toList.length + 1

private def parent : Vertex M → Vertex M
  | .inl w =>
    match w.fstIdx with
    | none => .inl Word.empty
    | some i => .inr ⟨i,tailAt M i w⟩
  | .inr ⟨_,u⟩ => .inl u.val

/-- The vertices are group elements and the canonical representatives
of their right cosets under each factor. The height derives from the
length of the reduced word of the inverse group element. -/
def tree : Rooted (Vertex M) where
  root := .inl Word.empty
  parent := parent M
  height := height M
  root_zero := rfl
  zero_root := by
    rintro (w | ⟨i,u⟩) zero
    · induction w using Word.consRecOn with
      | empty => rfl
      | cons i x w h ne ih => simp [height,Word.cons] at zero
    · simp [height] at zero
  lower := by
    rintro (w | ⟨i,u⟩) ne
    · induction w using Word.consRecOn with
      | empty => exact (ne rfl).elim
      | cons i x w h nonunit ih =>
        simp only [parent,height,Word.fstIdx_cons,tail_cons,Word.cons_toList,List.length_cons]
        omega
    · simp [parent,height]

theorem incident (w : CoprodI.Word M) (i : I) (u : Tip M i) :
    (tree M).Adj (.inl w) (.inr ⟨i,u⟩) ↔ tailAt M i w = u := by
  constructor
  · rintro (⟨_,eq⟩ | ⟨_,eq⟩)
    · change parent M (.inl w) = .inr ⟨i,u⟩ at eq
      rw [parent] at eq
      split at eq
      · contradiction
      · rename_i j h
        obtain ⟨rfl,k⟩ := Sigma.mk.inj (Sum.inr.inj eq)
        exact eq_of_heq k
    · have eq' : u.val = w := Sum.inl.inj eq
      exact Subtype.ext ((tail_outside M (eq' ▸ u.property)).trans eq'.symm)
  · intro eq
    by_cases old : w.fstIdx = some i
    · refine Or.inl ⟨?_,?_⟩
      · intro h
        have none : w.fstIdx = none := by rw [Sum.inl.inj h]; rfl
        rw [none] at old
        contradiction
      · change parent M (.inl w) = .inr ⟨i,u⟩
        simp [parent,old,eq]
    · refine Or.inr ⟨by intro h; contradiction,?_⟩
      exact congrArg Sum.inl ((congrArg Subtype.val eq).symm.trans (tail_outside M old))

private theorem bipartite {x y : Vertex M} (ed : (tree M).Adj x y) :
    (∃ w i u, x = .inl w ∧ y = .inr ⟨i,u⟩) ∨
    (∃ w i u, y = .inl w ∧ x = .inr ⟨i,u⟩) := by
  rcases x with w|⟨i,u⟩ <;> rcases y with z|⟨j,v⟩
  · rcases ed with ⟨ne,eq⟩|⟨ne,eq⟩
    · change parent M (.inl w) = .inl z at eq
      rw [parent] at eq
      split at eq
      · rename_i h
        exact (ne (by
          apply congrArg Sum.inl
          apply Word.ext
          cases hw : w.toList with
          | nil => rfl
          | cons l ls => simp [Word.fstIdx,hw] at h)).elim
      · contradiction
    · change parent M (.inl z) = .inl w at eq
      rw [parent] at eq
      split at eq
      · rename_i h
        exact (ne (by
          apply congrArg Sum.inl
          apply Word.ext
          cases hw : z.toList with
          | nil => rfl
          | cons l ls => simp [Word.fstIdx,hw] at h)).elim
      · contradiction
  · exact Or.inl ⟨w,j,v,rfl,rfl⟩
  · exact Or.inr ⟨z,i,u,rfl,rfl⟩
  · rcases ed with ⟨_,eq⟩|⟨_,eq⟩ <;> contradiction

private def shift (g : H) (w : CoprodI.Word M) : CoprodI.Word M :=
  Word.equiv (w.prod * g⁻¹)

@[simp] private theorem prod_shift (g : H) (w : CoprodI.Word M) :
    (shift M g w).prod = w.prod * g⁻¹ := Word.equiv.symm_apply_apply _

private theorem shift_one (w : CoprodI.Word M) : shift M 1 w = w := by
  change Word.equiv (w.prod * (1 : H)⁻¹) = w
  simp only [inv_one,mul_one]
  exact Word.equiv.apply_symm_apply w

private theorem shift_mul (g h : H) (w : CoprodI.Word M) :
    shift M (g*h) w = shift M g (shift M h w) := by
  change Word.equiv (w.prod * (g*h)⁻¹) = Word.equiv _
  rw [prod_shift,mul_inv_rev,mul_assoc]

private theorem tail_shift (i : I) (g : H) (w : CoprodI.Word M) :
    tailAt M i (shift M g w) = tailAt M i (shift M g (tailAt M i w).val) := by
  have factor : (of (Word.equivPair i w).head : H) * (tailAt M i w).val.prod = w.prod := by
    change (of (Word.equivPair i w).head : H) * (Word.equivPair i w).tail.prod = w.prod
    rw [←Word.prod_rcons]
    exact congrArg Word.prod ((Word.equivPair i).symm_apply_apply w)
  have move : shift M g w = of (Word.equivPair i w).head • shift M g (tailAt M i w).val := by
    apply Word.equiv.symm.injective
    change (shift M g w).prod = (_ • _ : CoprodI.Word M).prod
    rw [Word.prod_smul,prod_shift,prod_shift,←mul_assoc,factor]
  apply Subtype.ext
  change (Word.equivPair i (shift M g w)).tail = _
  rw [move,Word.equivPair_smul_same]
  rfl

private def move (g : H) : Vertex M → Vertex M
  | .inl w => .inl (shift M g w)
  | .inr ⟨i,u⟩ => .inr ⟨i,tailAt M i (shift M g u.val)⟩

def act : Action H (Vertex M) (tree M) where
  act := move M
  unit := by
    rintro (w|⟨i,u⟩)
    · exact congrArg Sum.inl (shift_one M w)
    · change (Sum.inr ⟨i,tailAt M i (shift M 1 u.val)⟩ : Vertex M) = .inr ⟨i,u⟩
      rw [shift_one]
      exact congrArg (fun u : Tip M i => (Sum.inr ⟨i,u⟩ : Vertex M)) (Subtype.ext (tail_outside M u.property))
  mul := by
    rintro g h (w|⟨i,u⟩)
    · exact congrArg Sum.inl (shift_mul M g h w)
    · change (Sum.inr ⟨i,tailAt M i (shift M (g*h) u.val)⟩ : Vertex M) =
        .inr ⟨i,tailAt M i (shift M g (tailAt M i (shift M h u.val)).val)⟩
      rw [shift_mul]
      exact congrArg (fun u : Tip M i => (Sum.inr ⟨i,u⟩ : Vertex M)) (tail_shift M i g _)
  edge := by
    intro g x y ed
    have one (w : CoprodI.Word M) (i : I) (u : Tip M i)
        (old : (tree M).Adj (.inl w) (.inr ⟨i,u⟩)) :
        (tree M).Adj (move M g (.inl w)) (move M g (.inr ⟨i,u⟩)) := by
      have eq := (incident M w i u).mp old
      apply (incident M ..).mpr
      exact (tail_shift M i g w).trans (by rw [eq])
    rcases bipartite M ed with ⟨w,i,u,rfl,rfl⟩ | ⟨w,i,u,rfl,rfl⟩
    · exact one w i u ed
    · exact (one w i u ed.symm).symm

theorem no_inversion : NoInversion (act M) := by
  intro g x y ed first second
  rcases bipartite M ed with ⟨w,i,u,rfl,rfl⟩ | ⟨w,i,u,rfl,rfl⟩ <;> contradiction

private theorem center_free (g : H) (w : CoprodI.Word M) (eq : shift M g w = w) : g = 1 := by
  have same := congrArg Word.prod eq
  rw [prod_shift] at same
  have inv : g⁻¹ = 1 := mul_left_cancel (same.trans (mul_one _).symm)
  simpa using inv

theorem trivial_edges (e : Edge (tree M)) :
    Subsingleton (Rim (a := act M) e) := by
  have singleton (g : Rim (a := act M) e) : g = 1 := by
    apply Subtype.ext
    rcases bipartite M e.edge with ⟨w,i,u,first,_⟩ | ⟨w,i,u,second,_⟩
    · have fixed := (show (act M).act g.val e.src = e.src from g.property.1)
      rw [first] at fixed
      exact center_free M g.val w (Sum.inl.inj fixed)
    · have fixed := (show (act M).act g.val e.dst = e.dst from g.property.2)
      rw [second] at fixed
      exact center_free M g.val w (Sum.inl.inj fixed)
  exact ⟨fun x y => (singleton x).trans (singleton y).symm⟩

theorem tip_stabilizer (i : I) (g : H) :
    (act M).act g (tip M i) = tip M i ↔ g ∈ (of : M i →* H).range := by
  constructor
  · intro eq
    have same : (tailAt M i (shift M g Word.empty)).val = Word.empty := by
      change (Sum.inr ⟨i,tailAt M i (shift M g Word.empty)⟩ : Vertex M) = .inr ⟨i,baseTip M i⟩ at eq
      exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj eq)).2)
    let w := shift M g Word.empty
    have eq' := congrArg Word.prod ((Word.equivPair i).symm_apply_apply w)
    rw [Word.equivPair_symm,Word.prod_rcons] at eq'
    change (of (Word.equivPair i w).head : H) * (tailAt M i w).val.prod = w.prod at eq'
    rw [same,Word.prod_empty,mul_one,show w = shift M g Word.empty from rfl,
      prod_shift,Word.prod_empty,one_mul] at eq'
    exact ⟨(Word.equivPair i w).head⁻¹,by rw [map_inv,eq',inv_inv]⟩
  · rintro ⟨x,rfl⟩
    change (Sum.inr ⟨i,tailAt M i (shift M (of x) Word.empty)⟩ : Vertex M) = .inr ⟨i,baseTip M i⟩
    have eq : shift M (of x) Word.empty = (of x⁻¹ : H) • Word.empty := by
      apply Word.equiv.symm.injective
      change (shift M (of x) Word.empty).prod = (_ • _ : CoprodI.Word M).prod
      rw [Word.prod_smul,prod_shift,Word.prod_empty,one_mul,mul_one,map_inv]
    apply congrArg (fun u : Tip M i => (Sum.inr ⟨i,u⟩ : Vertex M))
    apply Subtype.ext
    change (Word.equivPair i (shift M (of x) Word.empty)).tail = Word.empty
    rw [eq,Word.equivPair_smul_same]
    exact tail_outside M (i := i) (w := Word.empty) (baseTip M i).property

private theorem reach_tip (i : I) (u : Tip M i) :
    (act M).act u.val.prod⁻¹ (tip M i) = .inr ⟨i,u⟩ := by
  have eq : shift M u.val.prod⁻¹ Word.empty = u.val := by
    apply Word.equiv.symm.injective
    change (shift M u.val.prod⁻¹ Word.empty).prod = u.val.prod
    rw [prod_shift,Word.prod_empty,inv_inv,one_mul]
  change (Sum.inr ⟨i,tailAt M i (shift M u.val.prod⁻¹ Word.empty)⟩ : Vertex M) = .inr ⟨i,u⟩
  rw [eq]
  exact congrArg (fun u : Tip M i => (Sum.inr ⟨i,u⟩ : Vertex M)) (Subtype.ext (tail_outside M u.property))

theorem no_global_fixed [Nonempty I] (proper : ∀ i, (of : M i →* H).range ≠ ⊤) :
    ¬ ∃ v, ∀ g : H, (act M).act g v = v := by
  rintro ⟨w|⟨i,u⟩,all⟩
  · let i : I := Classical.choice inferInstance
    apply proper i
    apply top_unique
    intro g _
    have fixed := center_free M g w (Sum.inl.inj (all g))
    rw [fixed]
    exact Subgroup.one_mem _
  · let g : H := u.val.prod⁻¹
    have same : .inr ⟨i,u⟩ = tip M i := by
      have hits : (act M).act g (tip M i) = .inr ⟨i,u⟩ := reach_tip M i u
      have eq := (all g).trans hits.symm
      have inv := congrArg ((act M).act g⁻¹) eq
      simpa only [←act_mul,inv_mul_cancel,act_one] using inv
    apply proper i
    apply top_unique
    intro k _
    exact (tip_stabilizer M i k).mp (same ▸ all k)

#print axioms tip_stabilizer
#print axioms no_global_fixed
#print axioms no_inversion
#print axioms trivial_edges
end
end WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree
