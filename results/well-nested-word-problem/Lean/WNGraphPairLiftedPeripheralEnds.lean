import WNGraphPairSchreierCuts

namespace WellNestedWordProblem.GraphPair.Whitehead.CoverCut
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {E B Q:Type} [DecidableEq E] [DecidableEq B] [Group Q]
variable (π:FreeGroup E→*Q) (r:Q→FreeGroup E) (lift:∀q,π (r q)=q)

theorem part_left (h:π.ker) (g:FreeGroup E):part π r lift (h.val*g)=h*part π r lift g:=by
  apply Subtype.ext
  change h.val*g*(r (π (h.val*g)))⁻¹=h.val*(g*(r (π g))⁻¹)
  simp [map_mul,show π h.val=1 from h.property,mul_assoc]

/-- The splitting colour agrees on the two ends of any elevation whose
cyclic subgroup is carried by a factor of the splitting in the cover. -/
theorem elevation_ends (f:π.ker≃*FreeGroup B) (b:B→Bool) (x a:FreeGroup E) (n:ℕ)
    (z:π.ker) (eq:z.val=x*a^n*x⁻¹) (ne:z≠1)
    (carried:∃(k:FreeGroup B)(v:Bool),k⁻¹*f z*k∈sideSubgroup b v):
    ∃N:ℕ,∀j,N≤j →
      color π r lift f b (x*a^(n*j))=color π r lift f b (x*a⁻¹^(n*j)):=by
  obtain ⟨k,v,inside⟩:=carried
  let y:=k⁻¹*f z*k
  have yn:y≠1:=by
    intro e
    apply ne
    apply f.injective
    have killed:=congrArg (fun w:FreeGroup B=>k*w*k⁻¹) e
    simpa [y,mul_assoc] using killed
  let t:=f (part π r lift x)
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
  change firstSide b (f (part π r lift ((z^j).val*x)))=
    firstSide b (f (part π r lift ((z⁻¹^j).val*x)))
  rw [part_left,part_left,map_mul,map_mul,map_pow,map_pow,map_inv,zp,zm]
  simpa [t,mul_assoc] using ends j large

#print axioms elevation_ends
end WellNestedWordProblem.GraphPair.Whitehead.CoverCut
