import WellNestedWordProblem.RelativeSurfaceMaps.CayleyElevationAtlas
namespace WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
namespace Cyclic
variable {B:Type} [DecidableEq B] (w:List (B×Bool))

omit [DecidableEq B] in
theorem prefix_vertex (n:ℕ) (small:n≤w.length):vertex w n=FreeGroup.mk (w.take n):=by
  rcases small.lt_or_eq with lt|rfl
  · simp [vertex,←Int.natCast_ediv,←Int.natCast_mod,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
  · by_cases pos:0<w.length
    · have eq:=shift w pos 0 1
      simpa [vertex] using eq
    · have emp:w=[]:=List.length_eq_zero_iff.mp (by omega)
      subst w;simp [vertex]

theorem edge_read (pos:0<w.length) (z:ℤ):
    ∃b:B×Bool,(track w).step z=FreeGroup.mk [b]:=by
  let r:=z%(w.length:ℤ)
  have non:0≤r:=Int.emod_nonneg _ (by exact_mod_cast pos.ne')
  have lt:r<w.length:=Int.emod_lt_of_pos _ (by exact_mod_cast pos)
  have rr:(r.toNat:ℤ)=r:=Int.toNat_of_nonneg non
  have small:r.toNat<w.length:=by omega
  have rem:(track w).step z=(track w).step r:=by
    have rep:r+z/(w.length:ℤ)*w.length=z:=by simpa only [mul_comm (z/(w.length:ℤ))] using Int.emod_add_mul_ediv z w.length
    rw [←rep];exact (period w pos).int_mul _ _
  refine ⟨w[r.toNat],?_⟩
  refine rem.trans ((congrArg (track w).step rr).symm.trans ?_)
  change (vertex w (r.toNat:ℤ))⁻¹*vertex w ((r.toNat:ℤ)+1)=_
  rw [←Nat.cast_succ,prefix_vertex w _ small.le,prefix_vertex w _ small,List.take_succ_eq_append_getElem small,←FreeGroup.mul_mk]
  group

end Cyclic
namespace Roots
variable {B I Z:Type} [DecidableEq B] {H:Subgroup (FreeGroup B)} (R:Roots H Z I)

theorem viewed_step (p:R.elevations.Visit) (k:ℤ):∃d:B×Bool,(R.elevations.viewed p).step k=FreeGroup.mk [d]:=by
  rcases p with ⟨i,j,b⟩
  let w:=R.word (R.root i)
  cases b with
  | true=>exact Cyclic.edge_read w (R.positive _) (j.val+k)
  | false=>
    obtain ⟨d,eq⟩:=Cyclic.edge_read w (R.positive _) (j.val-k-1)
    refine ⟨(d.1,!d.2),?_⟩
    change ((Cyclic.track w).step _)⁻¹=_
    rw [eq,FreeGroup.inv_mk];rfl

theorem step_length (p:R.elevations.Visit) (z:ℤ):FreeGroup.norm ((R.elevations.viewed p).step z)=1:=by
  obtain ⟨⟨b,s⟩,eq⟩:=R.viewed_step p z
  rw [eq]
  cases s
  · change FreeGroup.norm ((FreeGroup.of b)⁻¹)=1
    simp
  · exact FreeGroup.norm_of _

theorem segment_length (p:R.elevations.Visit) (z:ℤ) (n:ℕ):
    FreeGroup.norm (((R.elevations.viewed p).at_ z)⁻¹*(R.elevations.viewed p).at_ (z+n))≤n:=by
  let l:=R.elevations.viewed p
  induction n with
  | zero=>simp
  | succ n ih=>
    change FreeGroup.norm ((l.at_ z)⁻¹*l.at_ (z+((n+1:ℕ):ℤ)))≤n+1
    rw [Nat.cast_succ,←add_assoc,l.move,←mul_assoc]
    exact (FreeGroup.norm_mul_le _ _).trans (by rw [show FreeGroup.norm (l.step (z+n))=1 from R.step_length ..];exact Nat.add_le_add_right ih 1)

#print axioms segment_length
end Roots
end WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
