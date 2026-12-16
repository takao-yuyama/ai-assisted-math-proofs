import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalLift

/-! Canonical retraction for a finite cubical local isometry to a
Salvetti complex. The finite-index subgroup is explicit and the
retraction fixes every original loop with its actual Artin label. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type} {E:L→L→Prop} (X:Local E V) [Finite V]

private theorem old_edge (a:L) {x y:V} (edge:X.edge a x y) (s:Artin E) :
    travel X (gen E a) (x,s)=(y,s*gen E a) := by
  rw [travel_gen]
  have dest:=rotation_eq (X.injective_edges a) (Or.inl edge)
  have k : displacement (X.injective_edges a) x=1 := by
    classical
    exact ite_eq_left (show ∃t,X.edge a x t from ⟨y,edge⟩)
  change (rotation (X.injective_edges a) x,s*gen E a^displacement (X.injective_edges a) x)=_
  rw [dest,k,zpow_one]

theorem original_travel {o x:V} {g:Artin E} (p:Path X o g x) (s:Artin E) :
    travel X g (o,s)=(x,s*g) := by
  induction p with
  | nil => simpa only [mul_one] using travel_one X _
  | plus a _ e ih => rw [travel_mul,ih,old_edge X a e,mul_assoc]
  | @minus x y g a _ e ih =>
    rw [travel_mul,ih]
    have back:=congrArg (travel X (gen E a)⁻¹) (old_edge X a e (s*g*(gen E a)⁻¹))
    rw [travel_inverse,inv_mul_cancel_right] at back
    simpa only [mul_assoc] using back.symm

noncomputable def readLoop (o:V) (k:pulledStabilizer X o) : Artin E := (travel X k.val (o,1)).2

theorem fixed_tracks (o:V) (k:pulledStabilizer X o) :
    Path X o (readLoop X o k) o ∧ ∀s,travel X k.val (o,s)=(o,s*readLoop X o k) := by
  obtain ⟨y,c,p,at_,word⟩:=all_tracks X k.val o
  have fix:actionHom X k.val o=o:=k.property
  have same : y=o := (actionHom X k.val).injective (at_.trans fix.symm)
  subst y
  have read : readLoop X o k=c:=by simpa only [readLoop,one_mul] using congrArg Prod.snd (word 1)
  exact read.symm ▸ ⟨p,word⟩

noncomputable def retraction (o:V) : pulledStabilizer X o →* loops X o where
  toFun k:=⟨readLoop X o k,(fixed_tracks X o k).1⟩
  map_one':=Subtype.ext (by change (travel X 1 (o,1)).2=1; rw [travel_one])
  map_mul' k l:=Subtype.ext (by
    change (travel X (k.val*l.val) (o,1)).2=readLoop X o k*readLoop X o l
    rw [travel_mul,(fixed_tracks X o k).2,one_mul,(fixed_tracks X o l).2])

theorem loops_le (o:V) : loops X o≤pulledStabilizer X o := fun _ p=>path_action X p

theorem virtual_retract (o:V) :
    ∃(K:Subgroup (Artin E)) (_:K.FiniteIndex) (inc:loops X o≤K) (r:K→*loops X o),
      ∀g:loops X o,r (Subgroup.inclusion inc g)=g := by
  let K:=pulledStabilizer X o
  let _ : K.FiniteIndex:=inferInstanceAs ((MulAction.stabilizer (Equiv.Perm V) o).comap (actionHom X)).FiniteIndex
  refine ⟨K,inferInstance,loops_le X o,retraction X o,?_⟩
  intro g
  apply Subtype.ext
  change (travel X g.val (o,1)).2=g.val
  rw [original_travel X g.property,one_mul]

#print axioms virtual_retract
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

