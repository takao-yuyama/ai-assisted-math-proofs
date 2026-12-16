import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralCover
import WellNestedWordProblem.RelativeSurfaceMaps.CyclicRefinements

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {G Q I J:Type} [Group G] [Group Q] [Fintype Q]
variable (π:G→*Q) (onto:Function.Surjective π) (r:I→G) (p:J→I) (d:J→ℕ)

def powered (j:J):G:=(r (p j))^(d j)

private def down {U V:Subgroup Q} (h:U≤V):Q⧸U→Q⧸V:=
  Quotient.map' id (fun _ _ s=>QuotientGroup.leftRel_apply.mpr (h (QuotientGroup.leftRel_apply.mp s)))

private theorem containing (j:J):Subgroup.zpowers (π (powered r p d j))≤Subgroup.zpowers (π (r (p j))):=by
  apply Subgroup.zpowers_le.mpr
  rw [powered,map_pow]
  exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _

def lower (x:Elevation π (powered r p d)):Elevation π r:=
  ⟨p x.1,down (containing π r p d x.1) x.2⟩

theorem lower_onto (all:Function.Surjective p):Function.Surjective (lower π r p d):=by
  rintro ⟨i,e⟩
  obtain ⟨j,rfl⟩:=all i
  exact ⟨⟨j,QuotientGroup.mk e.out⟩,Sigma.ext rfl (heq_of_eq (Quotient.out_eq' e))⟩

include onto in
theorem align (pos:∀j,0<d j) (enough:∀j,d j∣orderOf (π (r (p j))))
    (x:Elevation π (powered r p d)):
    ∃h:π.ker,rim π onto (powered r p d) x=h*rim π onto r (lower π r p d x)*h⁻¹:=by
  classical
  let y:=lower π r p d x
  let a:=r (p x.1)
  let s:=turn π onto (powered r p d) x
  let t:=turn π onto r y
  have src:π s=x.2.out:=projection ..
  have dst:π t=y.2.out:=projection ..
  have at_:(QuotientGroup.mk x.2.out:Components (π a))=y.2:=
    congrArg (down (containing π r p d x.1)) (Quotient.out_eq' x.2)
  have rel:y.2.out⁻¹*x.2.out∈Subgroup.zpowers (π a):=QuotientGroup.leftRel_apply.mp
    (Quotient.exact' ((Quotient.out_eq' y.2).trans at_.symm))
  obtain ⟨k,hk⟩:=rel
  change (π a)^k=y.2.out⁻¹*x.2.out at hk
  let u:=s*(a^k)⁻¹*t⁻¹
  have ker:u∈π.ker:=by change π _=1; simp only [u,map_mul,map_inv,map_zpow,src,dst,hk]; group
  refine ⟨⟨u,ker⟩,Subtype.ext ?_⟩
  let n:=orderOf (π a)
  have order:index π (powered r p d) x=n/(d x.1):=by
    change orderOf (π (a^d x.1))=_
    rw [map_pow,orderOf_pow_of_dvd (pos x.1).ne' (enough x.1)]
  have power:(a^(d x.1))^(index π (powered r p d) x)=a^n:=by
    rw [order,←pow_mul,Nat.mul_div_cancel' (enough x.1)]
  change s*((a^d x.1)^(index π (powered r p d) x))*s⁻¹=u*(t*a^n*t⁻¹)*u⁻¹
  rw [power]
  have com:Commute ((a^k)⁻¹) (a^n):=((Commute.refl a).zpow_left k).inv_left.pow_right n
  calc s*a^n*s⁻¹=s*((a^k)⁻¹*a^n*(a^k))*s⁻¹:=by rw [com.eq];simp [mul_assoc]
       _=u*(t*a^n*t⁻¹)*u⁻¹:=by dsimp [u];group

theorem live (unbounded:∀i,Function.Injective (fun k:ℤ=>(r i)^k)) (x:Elevation π r):
    Function.Injective (fun z:ℤ=>(rim π onto r x)^z):=by
  intro k l h
  let u:=turn π onto r x
  let b:=r x.1
  let n:=index π r x
  have eq:=congrArg Subtype.val h
  change ((MulAut.conj u) (b^n))^k=((MulAut.conj u) (b^n))^l at eq
  rw [←map_zpow,←map_zpow] at eq
  have e:=(MulAut.conj u).injective eq
  rw [←zpow_natCast,←zpow_mul,←zpow_mul] at e
  have ex:=unbounded x.1 e
  have positive:0<n:=orderOf_pos _
  exact mul_left_cancel₀ (by exact_mod_cast positive.ne') ex
#print axioms align
#print axioms live
end WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover
