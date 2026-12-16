import WNGraphPairSchreierSheets

namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {E B:Type} [DecidableEq E] [DecidableEq B] (H:Subgroup (FreeGroup E))

noncomputable def color (f:H≃*FreeGroup B) (b:B→Bool) (g:FreeGroup E):Bool:=firstSide b (f (projection H g))

theorem bounded [H.FiniteIndex] [Finite E] [Finite B] (f:H≃*FreeGroup B) (b:B→Bool):
    ∃N,∀g,N≤FreeGroup.norm g → ∀d,color H f b (g*letter d)=color H f b g:=by
  classical
  let _ : Fintype (Sheet H):=Fintype.ofFinite _
  let _ : Fintype E:=Fintype.ofFinite _
  let J:=Finset.univ.sup (fun p:Sheet H×Direction E=>FreeGroup.norm (f (jump H p.1 (letter p.2))))
  let S:=Finset.univ.sup (fun q:Sheet H=>FreeGroup.norm (rep H q))
  let ι:=H.subtype.comp f.symm.toMonoidHom
  obtain ⟨K,_,lip⟩:=lipschitz ι
  refine ⟨K*J+S+1,?_⟩
  intro g large d
  let h:=projection H g
  have hlen:FreeGroup.norm h.val≤K*FreeGroup.norm (f h):=by simpa [ι] using lip (f h)
  have dec:g=h.val*rep H (atSheet H g):=by simp [h,projection]
  have glen:FreeGroup.norm g≤FreeGroup.norm h.val+FreeGroup.norm (rep H (atSheet H g)):=by
    calc FreeGroup.norm g=FreeGroup.norm (h.val*rep H (atSheet H g)):=congrArg FreeGroup.norm dec
         _ ≤ _ :=FreeGroup.norm_mul_le ..
  have sr:FreeGroup.norm (rep H (atSheet H g))≤S:=Finset.le_sup (f:=fun q:Sheet H=>FreeGroup.norm (rep H q)) (Finset.mem_univ _)
  have far:J<FreeGroup.norm (f h):=by
    by_contra! hn
    have low:=Nat.mul_le_mul_left K hn
    omega
  have jd:FreeGroup.norm (f (jump H (atSheet H g) (letter d)))≤J:=
    Finset.le_sup (f:=fun p:Sheet H×Direction E=>FreeGroup.norm (f (jump H p.1 (letter p.2)))) (Finset.mem_univ (atSheet H g,d))
  simp only [color,projection_step,map_mul,firstSide]
  rw [head_after _ _ (lt_of_le_of_lt jd far)]

theorem both [H.FiniteIndex] [Finite E] [Finite B] (f:H≃*FreeGroup B) (b:B→Bool)
    (N:ℕ) (stable:∀g,N≤FreeGroup.norm g → ∀d,color H f b (g*letter d)=color H f b g)
    (v:B):∃p:TreeRay E,color H f b (vertex p N)=b v:=by
  let t:=f.symm (FreeGroup.of v)
  have ne:t.val≠1:=by
    intro h
    have ht:t=1:=Subtype.ext h
    have bad:FreeGroup.of v=1:=by simpa [t] using congrArg f ht
    exact FreeGroup.of_ne_one v bad
  let y:=t.val^(N+1)
  have big:N+1≤FreeGroup.norm y:=power_length ne _
  have yn:y≠1:=by intro eq; simp [eq] at big
  obtain ⟨p,hit⟩:=through y yn
  have keep:color H f b (vertex p (FreeGroup.norm y))=color H f b (vertex p N):=
    (eventual_color (color H f b) N stable).1 p _ (by omega)
  refine ⟨p,keep.symm.trans ?_⟩
  rw [hit]
  have part_eq:projection H y=t^(N+1):=by
    apply Subtype.ext
    exact congrArg Subtype.val (projection_mem H (t^(N+1)))
  simp [color,part_eq,t,firstSide,FreeGroup.toWord_of_pow,List.replicate_succ]

/-- The splitting colour agrees on the two ends of any elevation whose
cyclic subgroup is carried by a factor of the splitting in the cover. -/
theorem elevation_ends (f:H≃*FreeGroup B) (b:B→Bool) (x a:FreeGroup E) (n:ℕ)
    (z:H) (eq:z.val=x*a^n*x⁻¹) (ne:z≠1)
    (carried:∃(k:FreeGroup B)(v:Bool),k⁻¹*f z*k∈sideSubgroup b v):
    ∃N:ℕ,∀j,N≤j →
      color H f b (x*a^(n*j))=color H f b (x*a⁻¹^(n*j)):=by
  obtain ⟨k,v,inside⟩:=carried
  let y:=k⁻¹*f z*k
  have yn:y≠1:=by
    intro e
    apply ne
    apply f.injective
    have killed:=congrArg (fun w:FreeGroup B=>k*w*k⁻¹) e
    simpa [y,mul_assoc] using killed
  let t:=f (projection H x)
  obtain ⟨N,ends⟩:=peripheral_ends b v yn inside k (k⁻¹*t) (k⁻¹*t)
  refine ⟨N,fun j large=>?_⟩
  have positive:z.val^j*x=x*a^(n*j):=by rw [eq,conj_pow,pow_mul]; group
  have negative:z.val⁻¹^j*x=x*a⁻¹^(n*j):=by
    have inverse:z.val⁻¹=x*a⁻¹^n*x⁻¹:=by rw [eq,inv_pow]; group
    rw [inverse,conj_pow,pow_mul]; group
  have zp (j:ℕ):(f z)^j=k*y^j*k⁻¹:=by
    have y':y=k⁻¹*f z*(k⁻¹)⁻¹:=by simp [y]
    rw [y',conj_pow]; group
  have zm (j:ℕ):(f z)⁻¹^j=k*y⁻¹^j*k⁻¹:=by rw [inv_pow,zp,inv_pow]; group
  rw [←positive,←negative]
  change firstSide b (f (projection H ((z^j).val*x)))=
    firstSide b (f (projection H ((z⁻¹^j).val*x)))
  rw [projection_left,projection_left,map_mul,map_mul,map_pow,map_pow,map_inv,zp,zm]
  simpa [t,mul_assoc] using ends j large

#print axioms bounded
#print axioms both
#print axioms elevation_ends
end WellNestedWordProblem.GraphPair.Whitehead.Sheets
