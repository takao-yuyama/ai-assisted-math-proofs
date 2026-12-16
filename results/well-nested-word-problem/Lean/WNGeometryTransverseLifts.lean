import WNGeometryCentralizerSeparation
import WNGeometryCoverDegrees

/-! In a residual finite cover, arbitrarily many successive translates
of a transverse cyclic subgroup give distinct double cosets. -/
namespace WellNestedWordProblem.Geometry.TreeSplitting
variable {G:Type} [Group G] [Group.ResiduallyFinite G]

theorem separated_lifts (c d t:G) (M:Nat) (D:FiniteIndexNormalSubgroup G)
    (apart:∀k:Nat,0<k → k<M → ¬Commute (c^k) (t*d*t⁻¹)) :
    ∃N:Subgroup G,N.Normal ∧ N.FiniteIndex ∧ N≤D.toSubgroup ∧
      ∀i j:Fin M,i≠j → ∀n∈N,∀z:Int,c^(i:Nat)*t≠n*(c^(j:Nat)*t)*d^z := by
  classical
  let xs:List G:=((List.range M).filter (·≠0)).map (fun k=>c^k)
  have bad (s:G) (mem:s∈xs):¬Commute s (t*d*t⁻¹):=by
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp mem
    obtain ⟨lt,nz⟩:=List.mem_filter.mp hk
    exact apart k (Nat.pos_of_ne_zero (by simpa using nz)) (List.mem_range.mp lt)
  obtain ⟨K,finite,keep,drop⟩:=CentralizerSeparation.avoid (t*d*t⁻¹) xs bad
  let _ : K.FiniteIndex:=finite
  let N:=K.normalCore ⊓ D.toSubgroup
  let normal:N.Normal:=inferInstance
  have nk:N≤K:=fun u hu=>K.normalCore_le hu.1
  have ordered (i j:Nat) (lt:i<j) (up:j<M) (n:G) (hn:n∈N) (z:Int)
      (eq:c^j*t=n*(c^i*t)*d^z):False := by
    have powerj:c^j=c^i*c^(j-i):=by rw [←pow_add]; congr 1; omega
    have where_:c^(j-i)=((c^i)⁻¹*n*c^i)*(t*d^z*t⁻¹):=by
      calc c^(j-i)=(c^i)⁻¹*(c^j*t)*t⁻¹:=by rw [powerj]; group
           _=_:=by rw [eq]; group
    have first:(c^i)⁻¹*n*c^i∈K:=nk (by simpa using normal.conj_mem n hn (c^i)⁻¹)
    have second:t*d^z*t⁻¹∈K:=by
      have e:t*d^z*t⁻¹=(t*d*t⁻¹)^z:=map_zpow (MulAut.conj t) d z
      rw [e]; exact keep _ ((Commute.refl _).zpow_left _)
    apply drop (c^(j-i)) (List.mem_map.mpr ⟨j-i,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp; omega⟩,rfl⟩)
    rw [where_]; exact K.mul_mem first second
  refine ⟨N,normal,inferInstance,inf_le_right,?_⟩
  intro i j ne n hn z eq
  have diff:(i:Nat)≠(j:Nat):=fun e=>ne (Fin.ext e)
  rcases lt_or_gt_of_ne diff with lt|gt
  · apply ordered i j lt j.isLt n⁻¹ (N.inv_mem hn) (-z)
    rw [eq,zpow_neg]; group
  · exact ordered j i gt i.isLt n hn z eq

/-- The lifted generators lie in the same normal cover and no nonzero
power of one is conjugate in that cover to a power of another. -/
theorem transverse_cyclic_lifts (c d t:G) (M:Nat) (D:FiniteIndexNormalSubgroup G)
    (apart:∀k:Nat,0<k → k<M → ¬Commute (c^k) (t*d*t⁻¹))
    (mal:∀u:G,∀k:Int,k≠0 → u*d^k*u⁻¹∈Subgroup.zpowers d → u∈Subgroup.zpowers d) :
    ∃(N:Subgroup G) (b:Nat),N.Normal ∧ N.FiniteIndex ∧ N≤D.toSubgroup ∧ 0<b ∧
      (let a (i:Fin M):=c^(i:Nat)*t
       let x (i:Fin M):=a i*d^b*(a i)⁻¹
       (∀i,x i∈N) ∧ ∀i j:Fin M,i≠j → ∀n∈N,∀k l:Int,k≠0 → n*(x i)^k*n⁻¹≠(x j)^l) := by
  classical
  obtain ⟨N,normal,finite,sub,separate⟩:=separated_lifts c d t M D apart
  let _ : N.Normal:=normal; let _ : N.FiniteIndex:=finite
  obtain ⟨b,_,bp,_,mem,_,_⟩:=normal_cover_directions N d
  let a (i:Fin M):=c^(i:Nat)*t
  let x (i:Fin M):=a i*d^b*(a i)⁻¹
  have expand (i:Fin M) (k:Int):(x i)^k=a i*d^((b:Int)*k)*(a i)⁻¹:=by
    rw [zpow_mul,zpow_natCast]; exact (map_zpow (MulAut.conj (a i)) (d^b) k).symm
  refine ⟨N,b,normal,finite,sub,bp,fun i=>?_,?_⟩
  · simpa only [zpow_natCast] using (mem (a i) b).mpr (dvd_refl _)
  intro i j ne n hn k l kn eq
  let u:=(a j)⁻¹*n*a i
  have rel:u*d^((b:Int)*k)*u⁻¹=d^((b:Int)*l):=by
    calc u*d^((b:Int)*k)*u⁻¹=(a j)⁻¹*(n*(x i)^k*n⁻¹)*(a j):=by rw [expand]; dsimp [u]; group
         _=_:=by rw [eq,expand]; group
  obtain ⟨s,hs⟩:=mal u _ (mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt bp)) kn) (rel ▸ (show d^((b:Int)*l)∈Subgroup.zpowers d from ⟨_,rfl⟩))
  change d^s=u at hs
  apply separate j i (Ne.symm ne) n hn (-s)
  change a j=n*(a i)*d^(-s)
  rw [zpow_neg,hs]; dsimp [u]; group

#print axioms transverse_cyclic_lifts
end WellNestedWordProblem.Geometry.TreeSplitting
