import WellNestedWordProblem.CubicalGeometry.LongFillings
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPermuted

/-! For a retract of a residually finite group, the action on its
left cosets has finite equivariant images injective on any
prescribed finite set. This permits finite approximation of a
free group with basis indexed by those cosets. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {B D:Type} [Group B] [Group D]

def diagonal (D:Type) [Group D] : Subgroup (D×D) where
  carrier:={p|p.1=p.2}
  one_mem':=rfl
  mul_mem':=fun a b=>congrArg₂ (·*·) a b
  inv_mem':=fun a=>congrArg Inv.inv a

def cosetMap (H:Subgroup B) (J:Subgroup D) (π:B→*D) (sub:∀h∈H,π h∈J) : B⧸H→D⧸J :=
  Quotient.map' π (by
    intro a b hit
    rw [QuotientGroup.leftRel_eq] at hit ⊢
    change (π a)⁻¹*π b∈J
    rw [←map_inv,←map_mul]
    exact sub _ hit)

theorem cosetMap_equivariant (H:Subgroup B) (J:Subgroup D) (π:B→*D) (sub:∀h∈H,π h∈J) (g:B) (q:B⧸H) :
    cosetMap H J π sub (g•q)=π g•cosetMap H J π sub q := by
  induction q using Quotient.inductionOn with
  | h k => exact congrArg QuotientGroup.mk (π.map_mul g k)

def pairMap (r:B→*B) (K:FiniteIndexNormalSubgroup B) : B→*(B⧸K.toSubgroup)×(B⧸K.toSubgroup) :=
  let π:=QuotientGroup.mk' K.toSubgroup
  π.prod (π.comp r)

theorem on_diagonal (H:Subgroup B) (r:B→*B) (fix:∀h∈H,r h=h) (K:FiniteIndexNormalSubgroup B) :
    ∀h∈H,pairMap r K h∈diagonal (B⧸K.toSubgroup) := fun h hh=>congrArg (QuotientGroup.mk' K.toSubgroup) (fix h hh).symm

theorem finite_cosets [Group.ResiduallyFinite B] (H:Subgroup B) (r:B→*B) (into:∀b,r b∈H) (fix:∀h∈H,r h=h) (S:Finset (B⧸H)) :
    ∃K:FiniteIndexNormalSubgroup B,Set.InjOn (cosetMap H _ (pairMap r K) (on_diagonal H r fix K)) (S:Set (B⧸H)) := by
  classical
  let pairs:Finset ((B⧸H)×(B⧸H)):=(S×ˢS).filter (fun p=>p.1≠p.2)
  let diff (p:(B⧸H)×(B⧸H)):=p.1.out⁻¹*p.2.out
  let bad:=pairs.image (fun p=>diff p*(r (diff p))⁻¹)
  have absent:1∉bad:=by
    rintro h
    obtain ⟨p,hp,eq⟩:=Finset.mem_image.mp h
    have ne: p.1≠p.2 := (Finset.mem_filter.mp hp).2
    have inside:diff p∈H := (eq_of_mul_inv_eq_one eq) ▸ into (diff p)
    have same:(QuotientGroup.mk p.1.out:B⧸H)=QuotientGroup.mk p.2.out:=QuotientGroup.eq.mpr inside
    exact ne (by simpa only [QuotientGroup.out_eq'] using same)
  obtain ⟨K,miss⟩:=WellNestedWordProblem.CubicalGeometry.Depth.avoid bad absent
  let π:=QuotientGroup.mk' K.toSubgroup
  let φ:=pairMap r K
  let proj:=cosetMap H _ φ (on_diagonal H r fix K)
  refine ⟨K,?_⟩
  intro x hx y hy same
  by_contra ne
  have mem:(x,y)∈pairs:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,ne⟩
  have projOut (q:B⧸H): (QuotientGroup.mk (φ q.out) : _ ⧸diagonal (B⧸K.toSubgroup))=proj q :=
    congrArg proj (QuotientGroup.out_eq' q)
  have v:=QuotientGroup.eq.mp ((projOut x).trans (same.trans (projOut y).symm))
  have equal:π (diff (x,y))=π (r (diff (x,y))) := by
    change (π x.out)⁻¹*π y.out=(π (r x.out))⁻¹*π (r y.out) at v
    simpa only [diff,map_mul,map_inv] using v
  apply miss _ (Finset.mem_image_of_mem _ mem)
  exact (QuotientGroup.eq_one_iff _).mp (by change π (diff (x,y)*(r (diff (x,y)))⁻¹)=1; rw [map_mul,map_inv,equal,mul_inv_cancel])

#print axioms finite_cosets
end WellNestedWordProblem.MalnormalSpecialQuotients.Artin

