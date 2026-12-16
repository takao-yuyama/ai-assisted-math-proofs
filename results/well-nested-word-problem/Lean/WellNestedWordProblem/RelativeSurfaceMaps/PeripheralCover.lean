import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps
import WNSurfaceGraphFoldedMass
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
variable {G Q I:Type} [Group G] [Group Q] [Fintype Q]
variable (π:G→*Q) (onto:Function.Surjective π) (a:I→G)

abbrev Elevation:=(i:I)×Components (π (a i))
noncomputable def turn (e:Elevation π a):G:=(onto e.2.out).choose
theorem projection (e:Elevation π a):π (turn π onto a e)=e.2.out:=(onto _).choose_spec
noncomputable def index (e:Elevation π a):ℕ:=orderOf (π (a e.1))
noncomputable def rim (e:Elevation π a):π.ker:=
  ⟨turn π onto a e*(a e.1)^index π a e*(turn π onto a e)⁻¹,by
    change π _=1; simp [index,pow_orderOf_eq_one]⟩

noncomputable def map:Hom a (rim π onto a) where
  hom:=π.ker.subtype
  faithful:=Subtype.val_injective
  port:=Sigma.fst
  degree:=index π a
  positive _:=orderOf_pos _
  sign _:=true
  turn:=turn π onto a
  reads _:=rfl
  essential:=by
    rintro ⟨i,c⟩ ⟨j,e⟩ x eq ⟨n,hn⟩
    change i=j at eq; subst j
    let s (v:Components (π (a i))):=turn π onto a ⟨i,v⟩
    have reads (v:Components (π (a i))):π (s v)=v.out:=projection .. 
    change a i^n=(s e)⁻¹*x.val*s c at hn
    have image:(π (a i))^n=e.out⁻¹*c.out:=by
      simpa [map_zpow,reads,show π x.val=1 from x.property] using congrArg π hn
    have inside:e.out⁻¹*c.out∈Subgroup.zpowers (π (a i)):=⟨n,image⟩
    have equal:e=c:=(Quotient.out_eq' e).symm.trans
      ((Quotient.sound' (QuotientGroup.leftRel_apply.mpr inside)).trans (Quotient.out_eq' c))
    subst c
    have van:(π (a i))^n=1:=by simpa using image
    obtain ⟨l,hl⟩:=orderOf_dvd_iff_zpow_eq_one.mpr van
    refine ⟨rfl,l,Subtype.ext ?_⟩
    change ((MulAut.conj (s e)) ((a i)^orderOf (π (a i))))^l=x.val
    rw [←map_zpow,←zpow_natCast,←zpow_mul,←hl,hn,MulAut.conj_apply];group

private def names (i:I):Ends (Sigma.fst:Elevation π a→I) i≃Components (π (a i)) where
  toFun
    | ⟨⟨_,c⟩,rfl⟩=>c
  invFun c:=⟨⟨i,c⟩,rfl⟩
  left_inv:=by rintro ⟨⟨i,c⟩,rfl⟩; rfl
  right_inv _:=rfl

theorem sheets [Fintype I] (i:I):
    total (map π onto a).port (map π onto a).degree i=Fintype.card Q:=by
  classical
  change total (Sigma.fst:Elevation π a→I) (index π a) i=_
  rw [sum_over]
  calc _ = ∑_:Components (π (a i)),orderOf (π (a i)):=by
           apply Fintype.sum_equiv (names π a i)
           rintro ⟨⟨i,c⟩,rfl⟩; rfl
       _ = Fintype.card Q:=by
           simpa [Fintype.card_prod] using Fintype.card_congr (positions (π (a i)))
#print axioms map
#print axioms sheets
end WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover
