import WNGraphPairAffineCuts
namespace WellNestedWordProblem.GraphPair.RelativeTree
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] [DecidableEq G]

theorem outer_half (b:G) (hb:b≠1) : half ((shift*copy b*shift⁻¹:Affine G).left)=true := by
  have val:(shift*copy b*shift⁻¹:Affine G).left=FreeGroup.of 1*(FreeGroup.of b)⁻¹ := by
    simp only [shift,copy,SemidirectProduct.mul_left,SemidirectProduct.mul_right,SemidirectProduct.inv_left,
      SemidirectProduct.left_inl,SemidirectProduct.left_inr,SemidirectProduct.right_inl,SemidirectProduct.right_inr,
      map_one,MulAut.one_apply,mul_one,one_mul,inv_one,map_inv]
    simp [translate]
  rw [val,show (FreeGroup.of b)⁻¹=FreeGroup.mk [(b,false)] by rfl]
  simp [half,adjustedSide,distinguishes,FreeGroup.toWord_mul_mk_eq,hb.symm]

theorem separated (s:G→*Affine G) (proj:∀g,(s g).right=g) {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev)
    (ends:OneEnded ev) {a b:G} (long:¬IsOfFinOrder a) (nb:b≠1)
    (first:s a=copy a) (second:s b=shift*copy b*shift⁻¹) : False := by
  let F:Finset G:=(bad s ev m.letters).toFinset
  obtain ⟨B,finite,join⟩:=ends F F.finite_toSet
  have inj:Function.Injective (fun n:ℕ=>a^n):=injective_pow_iff_not_isOfFinOrder.mpr long
  have right:Function.Injective (fun n:ℕ=>b*a^n):=fun _ _ h=>inj (mul_left_cancel h)
  obtain ⟨_,⟨n,rfl⟩,nB⟩:=(Set.infinite_range_of_injective inj).exists_notMem_finite finite
  obtain ⟨_,⟨k,rfl⟩,kB⟩:=(Set.infinite_range_of_injective right).exists_notMem_finite finite
  have path:WalkIn (MullerSchupp.Layers.Edge ev) (fun v=>v∉bad s ev m.letters) (a^n) (b*a^k):=by
    simpa only [F,Finset.mem_coe,List.mem_toFinset] using join _ nB _ kB
  have cut:=along_walk s proj m path
  have value (i:ℕ):s (a^i)=copy (a^i):=by rw [map_pow,first,map_pow]
  rw [map_mul,value n,value k,second] at cut
  have prod (g:Affine G) (h:G):(g*copy h).left=g.left:=by simp [copy]
  rw [prod,outer_half b nb] at cut
  change false=true at cut
  contradiction

theorem separated_conjugate (s:G→*Affine G) (proj:∀g,(s g).right=g) (k:Affine G) (frame:k.right=1)
    {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) (ends:OneEnded ev) {a b:G} (long:¬IsOfFinOrder a) (nb:b≠1)
    (first:s a=k*copy a*k⁻¹) (second:s b=k*(shift*copy b*shift⁻¹)*k⁻¹) : False := by
  let s':G→*Affine G:=(MulAut.conj k⁻¹).toMonoidHom.comp s
  have eval (g:G):s' g=k⁻¹*s g*k:=by simp [s']
  have cancel (g:Affine G):k⁻¹*(k*g*k⁻¹)*k=g:=by group
  exact separated s' (fun g=>by rw [eval]; simp [frame,proj]) m ends long nb
    (by rw [eval,first,cancel]) (by rw [eval,second,cancel])

#print axioms separated_conjugate
end WellNestedWordProblem.GraphPair.RelativeTree
