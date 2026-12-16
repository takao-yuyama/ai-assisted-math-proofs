import WellNestedWordProblem.RelativeSurfaceMaps.OpenSurfaceJoin
namespace WellNestedWordProblem.SurfaceGraph.OpenSurface
variable {A B J K:Type} [Group A] [Group B]
abbrev Other {J:Type} (i:J):={x:J // x≠i}

def skip (f:J≃Fin (b+1)) (i:J):Other i≃Fin b:=
  (f.subtypeEquiv (p:=fun j=>j≠i) (q:=fun k=>k≠f i) (fun j=>not_congr f.injective.eq_iff.symm)).trans
    (finSuccAboveEquiv (f i)).symm

theorem skip_name (f:J≃Fin (b+1)) (i:J) (j:Other i):(f i).succAbove (skip f i j)=f j.val:=by
  have x:=(finSuccAboveEquiv (f i)).apply_symm_apply (⟨f j.val,f.injective.ne j.property⟩)
  exact congrArg Subtype.val x

structure Named (rim:J→A) (g b:ℕ) where
  chart:Model A g b
  slot:J≃Fin b
  turn:J→A
  reads:∀j,chart.generators.boundary (slot j)=turn j*rim j*(turn j)⁻¹

def Named.basic (m:Model A g b):Named m.generators.boundary g b:=
  ⟨m,Equiv.refl _,fun _=>1,fun _=>by simp⟩

variable {r:J→A} {s:K→B}
def combined (r:J→A) (s:K→B) (i:J) (j:K):Other i⊕Other j→Edge.Union (r i) (s j)
  | .inl x=>Edge.lhs _ _ (r x.val)
  | .inr x=>Edge.rhs _ _ (s x.val)

/-- This operation can be iterated without reselecting representatives
of any unused physical boundary. -/
theorem Named.join (P:Named r g (b+1)) (Q:Named s h (c+1)) (i:J) (j:K):
    Nonempty (Named (combined r s i j) (g+h) (b+c)):=by
  obtain ⟨l⟩:=mark_last P.chart (P.slot i)
  obtain ⟨v⟩:=mark_last Q.chart (Q.slot j)
  let t:=l.turn*P.turn i
  let u:=v.turn*Q.turn j
  have ht:leftEnd l.model=t*r i*t⁻¹:=by rw [leftEnd,l.end_value,P.reads]; dsimp [t];group
  have hu:leftEnd v.model=u*s j*u⁻¹:=by rw [leftEnd,v.end_value,Q.reads]; dsimp [u];group
  let e:=reframe t u ht hu
  let names:=((skip P.slot i).sumCongr (skip Q.slot j)).trans finSumFinEquiv
  let turn':Other i⊕Other j→Edge.Union (r i) (s j):=Sum.elim (fun x=>Edge.lhs _ _ (t⁻¹*P.turn x.val)) (fun x=>Edge.rhs _ _ (u⁻¹*Q.turn x.val))
  refine ⟨⟨carry (jointModel l.model v.model) e,names,turn',?_⟩⟩
  rintro (x|y)
  · change (carry _ e).generators.boundary (Fin.castAdd c (skip P.slot i x))=Edge.lhs _ _ (t⁻¹*P.turn x.val)*Edge.lhs _ _ (r x.val)*(Edge.lhs _ _ (t⁻¹*P.turn x.val))⁻¹
    rw [carry_boundary (jointModel l.model v.model) e _,joint_left l.model v.model]
    change conjugated t u ht hu (Edge.lhs _ _ _)=_
    rw [conjugated_left,l.remaining,skip_name,P.reads]
    simp only [map_mul,map_inv];group
  · change (carry _ e).generators.boundary (Fin.natAdd b (skip Q.slot j y))=Edge.rhs _ _ (u⁻¹*Q.turn y.val)*Edge.rhs _ _ (s y.val)*(Edge.rhs _ _ (u⁻¹*Q.turn y.val))⁻¹
    rw [carry_boundary (jointModel l.model v.model) e _,joint_right l.model v.model]
    change conjugated t u ht hu (Edge.rhs _ _ _)=_
    rw [conjugated_right,v.remaining,skip_name,Q.reads]
    simp only [map_mul,map_inv];group
#print axioms Named.join
end WellNestedWordProblem.SurfaceGraph.OpenSurface
