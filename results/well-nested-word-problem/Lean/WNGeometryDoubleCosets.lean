import WNQuasiconvexHeightOrbits
import WNGeometryPeripheralSubgroups
import WNGeometryConeExtension

/-! A finite pool of double-coset representatives controls the original
cyclic directions that have a nonzero power in a fixed quasiconvex
subgroup. Representatives are bounded in the original ordinary metric. -/
namespace WellNestedWordProblem.Geometry.Transverse
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem double_coset_pool (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H K:Subgroup G) (P Q:Nat) (hq:IsQuasiconvex m H P) (kq:IsQuasiconvex m K Q)
    (g:G) (large:{x:G | x∈H ∧ g⁻¹*x*g∈K}.Infinite) :
    ∃t∈MullerSchupp.Treewidth.finiteBall m 1 (2*(max P Q+4*C)),∃h∈H,∃z∈K,g=h*t*z := by
  classical
  let O:=wordDistance m
  let groups (i:Bool):Subgroup G:=if i then K else H
  let coset (i:Bool):G:=if i then g else 1
  have qc (i:Bool):IsQuasiconvex m (groups i) (max P Q) := by
    cases i
    · intro arc a b j hj; obtain ⟨x,hx,d⟩:=hq arc a b j hj; exact ⟨x,hx,d.trans (Nat.le_max_left ..)⟩
    · intro arc a b j hj; obtain ⟨x,hx,d⟩:=kq arc a b j hj; exact ⟨x,hx,d.trans (Nat.le_max_right ..)⟩
  have many:{x:G | ∀i,(coset i)⁻¹*x*coset i∈groups i}.Infinite := large.mono (by
    intro x hx i; cases i <;> simp [coset,groups,hx.1,hx.2])
  obtain ⟨v,atV⟩:=coset_center m C (max P Q) hyp groups coset qc many
  obtain ⟨h,hh,left⟩:=atV false; obtain ⟨z,hz,right⟩:=atV true
  change h∈H at hh; change z∈K at hz
  change O.d v (1*h)≤_ at left; rw [one_mul] at left
  change O.d v (g*z)≤_ at right
  let t:=h⁻¹*(g*z)
  refine ⟨t,MullerSchupp.Treewidth.contains_ball m 1 t _ ?_,h,hh,z⁻¹,K.inv_mem hz,by dsimp [t]; group⟩
  change O.d 1 t≤_
  have d:O.d 1 t=O.d h (g*z) := by simpa [t] using translated m h⁻¹ h (g*z)
  rw [d]; have e:=O.triangle h v (g*z); rw [O.symm h v] at e; omega

theorem axis_quasiconvex (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P) (C:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (j:J) : ∃Q,IsQuasiconvex m (Subgroup.zpowers (A.gen (A.base j))) Q := by
  let B:=peripheralSubgroup P j
  let d:=A.gen (A.base j)
  have sub:Subgroup.zpowers d≤B:=Subgroup.zpowers_le.mpr (PeripheralQuasiconvex.generator_mem P sound j)
  obtain ⟨⟨Q,qc⟩,_⟩:=PeripheralQuasiconvex.peripheral_data m P sound big embedded j
  let R:=((P.reps j).map m.norm.len).sum
  refine ⟨_,hausdorff (OrdinaryHyperbolicity.geodesic m) C hyp (B:Set G) (Subgroup.zpowers d:Set G) Q R qc
    (fun t ht=>⟨t,sub ht,by rw [(wordDistance m).refl]; omega⟩) ?_⟩
  intro t ht
  obtain ⟨b,r,hr,n,eq⟩:=P.spell j t ht
  let e:=sign b (n:Int)
  change t=MullerSchupp.CyclicWeightCoordinates.zpow d e*r at eq
  rw [Combing.integerPower] at eq
  refine ⟨d^e,Subgroup.mem_zpowers_iff.mpr ⟨e,rfl⟩,?_⟩
  rw [(wordDistance m).symm,eq]
  exact (MullerSchupp.CenterGeometry.dist_offset m.norm _ _).le.trans (List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem hr))

theorem cyclic_pool (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) (P:Nat) (hq:IsQuasiconvex m H P)
    (d:G) (Q:Nat) (dq:IsQuasiconvex m (Subgroup.zpowers d) Q)
    (inj:Function.Injective (fun z:Int=>d^z)) (g:G) (n:Int) (nz:n≠0) (inside:g*d^n*g⁻¹∈H) :
    ∃t∈MullerSchupp.Treewidth.finiteBall m 1 (2*(max P Q+4*C)),∃h∈H,∀z:Int,
      g*d^z*g⁻¹=h*(t*d^z*t⁻¹)*h⁻¹ := by
  let c:=MulAut.conj g
  have ex (i:Int):c (d^(n*i))∈{x:G | x∈H ∧ g⁻¹*x*g∈Subgroup.zpowers d} := by
    have hi:c (d^(n*i))=(c (d^n))^i:=by rw [zpow_mul,map_zpow]
    refine ⟨hi ▸ H.zpow_mem inside i,?_⟩
    change g⁻¹*(g*d^(n*i)*g⁻¹)*g∈Subgroup.zpowers d
    simpa [mul_assoc] using (Subgroup.mem_zpowers_iff.mpr ⟨n*i,rfl⟩ : d^(n*i)∈Subgroup.zpowers d)
  have large:{x:G | x∈H ∧ g⁻¹*x*g∈Subgroup.zpowers d}.Infinite :=
    by
      apply (Set.infinite_range_of_injective (f:=fun i:Int=>c (d^(n*i))) (fun i j eq=>mul_left_cancel₀ nz (inj (c.injective eq)))).mono
      rintro _ ⟨i,rfl⟩; exact ex i
  obtain ⟨t,small,h,hh,_,⟨u,rfl⟩,eq⟩:=double_coset_pool m C hyp H (Subgroup.zpowers d) P Q hq dq g large
  refine ⟨t,small,h,hh,?_⟩
  intro z; rw [eq]
  have commute:d^u*d^z*(d^u)⁻¹=d^z := by rw [←zpow_add,←zpow_neg,←zpow_add]; congr 1; omega
  calc
    _=h*(t*(d^u*d^z*(d^u)⁻¹)*t⁻¹)*h⁻¹ := by group
    _=_ := by rw [commute]

#print axioms cyclic_pool
end WellNestedWordProblem.Geometry.Transverse
