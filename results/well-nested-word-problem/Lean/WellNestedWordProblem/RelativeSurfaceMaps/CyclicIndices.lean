import WellNestedWordProblem.RelativeSurfaceMaps.CyclicCovers
namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicCover
open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

variable {I E:Type} [Fintype I]

theorem multiple_order (w:Multiword I E) (d:ℕ) [NeZero d] (h:Minimal w) (i:I)
    (positive:0<(w i).length):
    d∣orderOf (projection w d h (eval (w i))):=by
  let a:=projection w d h (eval (w i))
  have laps (n:ℕ) (z:ZMod d):
      (a^n)⁻¹ (point w d i 0 positive z)=point w d i 0 positive (z+n):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ,mul_inv_rev,Equiv.Perm.mul_apply,ih]
      exact (lap w d h i positive (z+n)).trans (by simp [Nat.cast_add,add_assoc])
  have travel:=laps (orderOf a) 0
  rw [pow_orderOf_eq_one,inv_one] at travel
  have closed:(orderOf a:ZMod d)=0:=by simpa [point] using (congrArg Prod.snd travel).symm
  exact (ZMod.natCast_eq_zero_iff _ _).mp closed

/-- A finite list of nontrivial elements of a free group simultaneously
have image-orders divisible by a prescribed positive integer. -/
theorem finite_permutation_cover [DecidableEq E] (a:I→FreeGroup E) (live:∀i,a i≠1)
    (d:ℕ) [NeZero d]:
    ∃(T:Type) (_:Fintype T) (φ:FreeGroup E→*Equiv.Perm T),∀i,d∣orderOf (φ (a i)):=by
  classical
  let w:Multiword I E:=fun i=>(a i).toWord
  have reads (i:I):eval (w i)=a i:=by rw [←mk_eval]; exact FreeGroup.mk_toWord
  obtain ⟨v,⟨f,rows⟩,minimal⟩:=minimize w
  let π:=projection v d minimal
  refine ⟨State v d,inferInstance,π.comp f.toMonoidHom,?_⟩
  intro i
  obtain ⟨g,hg⟩:=rows i
  rw [reads] at hg
  have pos:0<(v i).length:=by
    by_contra! z
    have emp:=List.length_eq_zero_iff.mp (Nat.le_zero.mp z)
    have trivial:f (a i)=1:=by
      rw [emp] at hg
      simpa [eval,mul_assoc] using congrArg (fun y=>g*y*g⁻¹) hg.symm
    exact live i (f.injective (trivial.trans f.map_one.symm))
  have sem:SemiconjBy (π g) (π (eval (v i))) (π (f (a i))):=by
    change π g*π (eval (v i))=π (f (a i))*π g
    rw [hg,map_mul,map_mul,map_inv];group
  exact (SemiconjBy.orderOf_eq _ sem) ▸ multiple_order v d minimal i pos

theorem kernel_meets {G Q:Type} [Group G] [Group Q] (φ:G→*Q) (a:G) (n:ℕ)
    (dvd:n∣orderOf (φ a)):
    Subgroup.zpowers a⊓φ.ker=Subgroup.zpowers (a^n)⊓φ.ker:=by
  ext x
  constructor
  · rintro ⟨⟨k,hk⟩,ker⟩
    change a^k=x at hk
    rw [←hk] at ker
    have kills:(φ a)^k=1:=by simpa [MonoidHom.mem_ker] using ker
    have div:(n:ℤ)∣k:=(Int.natCast_dvd_natCast.mpr dvd).trans (orderOf_dvd_iff_zpow_eq_one.mpr kills)
    obtain ⟨l,hl⟩:=div
    refine ⟨⟨l,?_⟩,hk ▸ ker⟩
    change (a^n)^l=x
    rw [←zpow_natCast,←zpow_mul,←hl,hk]
  · rintro ⟨⟨k,hk⟩,ker⟩
    exact ⟨⟨(n:ℤ)*k,by simpa only [zpow_mul,zpow_natCast] using hk⟩,ker⟩

/-- The genuine intersections of all cyclic vertex and edge subgroups
coincide in a finite-index normal subgroup. They therefore also
coincide in every further refinement. -/
theorem clean_cyclic_indices [DecidableEq E] (a:I→FreeGroup E) (live:∀i,a i≠1)
    (degree:I→ℕ) (pos:∀i,0<degree i):
    ∃N:Subgroup (FreeGroup E),N.Normal ∧ N.FiniteIndex ∧ ∀K≤N,∀i,
      Subgroup.zpowers (a i)⊓K=Subgroup.zpowers ((a i)^(degree i))⊓K:=by
  classical
  let d:=∏i,degree i
  let _ :NeZero d:=⟨(Finset.prod_pos (fun i _=>pos i)).ne'⟩
  obtain ⟨T,tFin,φ,orders⟩:=finite_permutation_cover a live d
  refine ⟨φ.ker,inferInstance,inferInstance,?_⟩
  intro K le i
  have m:degree i∣d:=Finset.dvd_prod_of_mem degree (Finset.mem_univ i)
  have one:=kernel_meets φ (a i) (degree i) (m.trans (orders i))
  calc Subgroup.zpowers (a i)⊓K=(Subgroup.zpowers (a i)⊓φ.ker)⊓K:=by rw [inf_assoc,inf_eq_right.mpr le]
       _=(Subgroup.zpowers ((a i)^(degree i))⊓φ.ker)⊓K:=by rw [one]
       _=Subgroup.zpowers ((a i)^(degree i))⊓K:=by rw [inf_assoc,inf_eq_right.mpr le]
#print axioms finite_permutation_cover
#print axioms clean_cyclic_indices
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicCover
