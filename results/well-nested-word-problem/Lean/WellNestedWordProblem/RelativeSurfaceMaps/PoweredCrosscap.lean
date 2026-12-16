import WellNestedWordProblem.RelativeSurfaceMaps.PoweredQuadraticFamily
import WellNestedWordProblem.RelativeSurfaceMaps.EvenPeripheralSheets
import WNSurfaceGraphCrosscapDouble

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {J:Type} [Fintype J]

theorem powered_crosscap (r b:ℕ) (p:J→Crosscap.Faces b) (all:Function.Surjective p)
    (d:J→ℕ) (pos:∀j,0<d j) (live:∀i:Crosscap.Faces b,Function.Injective (fun z:ℤ=>(value FreeGroup.of (Crosscap.rims (r+1) b i))^z)):
    ∃S:QuadraticFamily (Cover.powered (fun i=>value FreeGroup.of (Crosscap.rims (r+1) b i)) p d),
      S.defect=(S.sheets:ℤ)*(r+b):=by
  classical
  let π:=Crosscap.orientation (r+1) b
  let w:=Crosscap.rims (r+1) b
  let a:=Cover.powered (fun i=>value FreeGroup.of (w i)) p d
  obtain ⟨T,root⟩:=exists_tree π (Crosscap.onto r b)
  let B:=Schreier.Name π T
  let β:=basis π T root
  let S:=Crosscap.Side
  let W (z:Crosscap.Ends b):=collapse π T (Crosscap.half π z.2 (w z.1))
  have painted:Function.Bijective (letterAt (fun j=>Crosscap.paint π 1 (w j))):=by
    rw [show (fun j=>Crosscap.paint π 1 (w j))=Crosscap.pattern (r+1) b from funext (Crosscap.painted _ _)]
    exact Crosscap.all_once ..
  have once:Function.Bijective (letterAt W):=collapsed_bijective π T _ (Crosscap.half_once π _ painted)
  let base (z:Crosscap.Ends b):=value FreeGroup.of (W z)
  let t (s:S):=path π T s
  have at_ (z:Crosscap.Ends b):(β (base z)).val=t z.2*signed (z.2==.front) (value FreeGroup.of (w z.1))*(t z.2)⁻¹:=
    Crosscap.half_read π T root _ (Crosscap.even _ _ _) _
  have unbounded (z:Crosscap.Ends b):Function.Injective (fun k:ℤ=>(base z)^k):=by
    intro i j eq
    have h:=congrArg (fun x:FreeGroup B=>(β x).val) eq
    simp only [map_zpow,Subgroup.coe_zpow,at_] at h
    change ((MulAut.conj (t z.2)) (signed (z.2==.front) (value FreeGroup.of (w z.1))))^i=
      ((MulAut.conj (t z.2)) (signed (z.2==.front) (value FreeGroup.of (w z.1))))^j at h
    rw [←map_zpow,←map_zpow] at h
    have h':=(MulAut.conj (t z.2)).injective h
    cases s:z.2 <;> exact live z.1 (by simpa [w,s,signed,inv_zpow] using h')
  let q:J×S→Crosscap.Ends b:=Prod.map p id
  let power:=Cover.powered base q (fun j=>d j.1)
  let orient (j:J×S):=j.2==Crosscap.Side.front
  have reads (j:J×S):(β (power j)).val=t j.2*signed (orient j) (a j.1)*(t j.2)⁻¹:=by
    change (β ((base (q j))^d j.1)).val=_
    rw [map_pow,Subgroup.coe_pow,at_]
    change ((MulAut.conj (t j.2)) (signed (orient j) (value FreeGroup.of (w (p j.1)))))^_=_
    rw [←map_pow,MulAut.conj_apply]
    cases h:orient j <;> simp [a,Cover.powered,signed,h,inv_pow]
  let F:=Hom.evenSheets π a (fun j=>by simp [a,π,Cover.powered,w,Crosscap.even]) power β.toMonoidHom β.injective orient
    (fun x=>t x.2) (fun x=>path_image π T root _) reads
  have q_onto:Function.Surjective q:=by rintro ⟨i,s⟩;obtain ⟨j,rfl⟩:=all i;exact ⟨(j,s),rfl⟩
  obtain ⟨P,ratio⟩:=powered_quadratic W once unbounded q q_onto (fun j=>d j.1) (fun j=>pos j.1)
  let ans:=P.post F (Fintype.card S) Fintype.card_pos sheet_mass
  refine ⟨ans,?_⟩
  change P.defect=((Fintype.card S*P.sheets:ℕ):ℤ)*(r+b)
  rw [ratio]
  have two:Fintype.card S=2:=by decide
  have rank:=cover_rank π T
  change (Nat.card B:ℤ)-1=(Fintype.card S:ℤ)*((Fintype.card (Crosscap.Name (r+1) b):ℤ)-1) at rank
  change (P.sheets:ℤ)*((Nat.card B:ℤ)-1)=_
  rw [rank,two];simp [Crosscap.Name];ring
#print axioms powered_crosscap
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
