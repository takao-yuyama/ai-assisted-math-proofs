import WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction
import Mathlib.Tactic.Group

/-! Intersections of a based finite local group with a conjugate
parabolic at an actual path endpoint are exactly the finite local
groups using the labels of that parabolic at the new basepoint. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {L V:Type} {E:L→L→Prop} (D:L→Prop) (X:Local E V) (o:V)

def conjugatedAt (c:Artin E) : Subgroup (loops X o) :=
  (inducedSubgroup E D).comap ((MulAut.conj c⁻¹).toMonoidHom.comp (loops X o).subtype)

theorem mem_conjugated (c:Artin E) (g:loops X o) :
    g∈conjugatedAt D X o c ↔ c⁻¹*g.val*c∈inducedSubgroup E D := by simp [conjugatedAt,MulAut.conj_apply]

def insert {x:V} {c:Artin E} (walk:Path X o c x) :
    loops (sublocal D X) x →* conjugatedAt D X o c where
  toFun a:=by
    let k:=inclusion E D a.val
    let w:Path X o (c*k*c⁻¹) o:=(walk.append (extend_path D X a.property)).append walk.reverse
    refine ⟨⟨c*k*c⁻¹,w⟩,(mem_conjugated D X o c _).mpr ?_⟩
    change c⁻¹*(c*k*c⁻¹)*c∈inducedSubgroup E D
    rw [show c⁻¹*(c*k*c⁻¹)*c=k by group,←range_eq D]
    exact ⟨a.val,rfl⟩
  map_one':=by apply Subtype.ext; apply Subtype.ext; change c*inclusion E D 1*c⁻¹=1; simp
  map_mul' a b:=by
    apply Subtype.ext; apply Subtype.ext
    change c*inclusion E D (a.val*b.val)*c⁻¹=(c*inclusion E D a.val*c⁻¹)*(c*inclusion E D b.val*c⁻¹)
    rw [map_mul]; group

noncomputable def parabolicModel [Finite V] {x:V} {c:Artin E} (walk:Path X o c x) :
    loops (sublocal D X) x ≃* conjugatedAt D X o c := by
  apply MulEquiv.ofBijective (insert D X o walk)
  constructor
  · intro a b eq
    have h:c*inclusion E D a.val*c⁻¹=c*inclusion E D b.val*c⁻¹:=congrArg (fun k=>(k.val:loops X o).val) eq
    exact Subtype.ext (injective D (mul_left_cancel (mul_right_cancel h)))
  · intro k
    have h: c⁻¹*k.val.val*c∈inducedSubgroup E D:=(mem_conjugated D X o c _).mp k.property
    rw [←range_eq D] at h
    obtain ⟨u,h⟩:=h
    have accepted:Path X x (inclusion E D u) x:=h ▸ (walk.reverse.append k.val.property).append walk
    refine ⟨⟨u,restrict_path D X accepted⟩,?_⟩
    apply Subtype.ext; apply Subtype.ext
    change c*inclusion E D u*c⁻¹=k.val.val
    rw [h]; group

#print axioms parabolicModel
end WellNestedWordProblem.MalnormalSpecialQuotients.LabelRestriction

