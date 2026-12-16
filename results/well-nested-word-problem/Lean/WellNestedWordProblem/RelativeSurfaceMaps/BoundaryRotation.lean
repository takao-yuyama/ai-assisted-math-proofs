import WNSurfaceGraphWeightedSeams
namespace WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {I J:Type} [Finite J] (toRim:J→I) (onto:Function.Surjective toRim)
abbrev Fiber (i:I):={j:J // toRim j=i}
noncomputable def first (i:I):Fiber toRim i:=⟨(onto i).choose,(onto i).choose_spec⟩
noncomputable def turn (i:I):Equiv.Perm (Fiber toRim i):=by
  let _:=Fintype.ofFinite (Fiber toRim i)
  let e:=Fintype.equivFin (Fiber toRim i)
  exact e.trans ((finRotate _).trans e.symm)
theorem moves (i:I) [Nontrivial (Fiber toRim i)] (j:Fiber toRim i):turn toRim i j≠j:=by
  classical
  let _:=Fintype.ofFinite (Fiber toRim i)
  have two:2≤Fintype.card (Fiber toRim i):=Fintype.one_lt_card
  let e:=Fintype.equivFin (Fiber toRim i)
  intro same
  have rot:finRotate _ (e j)=e j:=by simpa [turn,e] using congrArg e same
  have move (n:ℕ) (h:2≤n) (k:Fin n):finRotate n k≠k:=by
    match n with
    | 0|1=>omega
    | n+2=>
      by_cases atEnd:k=Fin.last (n+1)
      · subst k; rw [finRotate_last]; intro eq; have:=congrArg Fin.val eq; simp at this
      · have shift:=coe_finRotate_of_ne_last atEnd; intro id; rw [id] at shift; omega
  exact move _ two _ rot
theorem changes (i:I) (j:Fiber toRim i) (remaining:j≠first toRim onto i):turn toRim i j≠j:=by
  let _ : Nontrivial (Fiber toRim i):=⟨j,first toRim onto i,remaining⟩
  exact moves toRim i j
abbrev Rest:=(i:I)×{j:Fiber toRim i // j≠first toRim onto i}
abbrev Parts:=Bool⊕Rest toRim onto
def Rims:Parts toRim onto→Type | .inl _=>I | .inr _=>Bool
noncomputable def name : (v:Parts toRim onto)→Rims toRim onto v→J
  | .inl true,i=>(first toRim onto i).val
  | .inl false,i=>(turn toRim i (first toRim onto i)).val
  | .inr ⟨_,j⟩,true=>j.val.val
  | .inr ⟨i,j⟩,false=>(turn toRim i j.val).val
theorem along (b:Bool) (i:I):toRim (name toRim onto (.inl b) i)=i:=by
  cases b with
  | false=>exact (turn toRim i (first toRim onto i)).property
  | true=>exact (first toRim onto i).property
theorem annulus_distinct (k:Rest toRim onto):name toRim onto (.inr k) true≠name toRim onto (.inr k) false:=
  fun eq=>changes toRim onto k.1 k.2.val k.2.property (Subtype.ext eq.symm)
noncomputable def feed (i:I) (v:Fiber toRim i) (b:Bool):(p:Parts toRim onto)×Rims toRim onto p:=by
  classical
  exact if h:v=first toRim onto i then ⟨.inl b,i⟩ else ⟨.inr ⟨i,v,h⟩,b⟩
noncomputable def unpack : ((p:Parts toRim onto)×Rims toRim onto p)→((i:I)×Fiber toRim i)×Bool
  | ⟨.inl b,i⟩=>(⟨i,first toRim onto i⟩,b)
  | ⟨.inr ⟨i,v⟩,b⟩=>(⟨i,v.val⟩,b)
noncomputable def physical : (((i:I)×Fiber toRim i)×Bool)≃(p:Parts toRim onto)×Rims toRim onto p where
  toFun v:=feed toRim onto v.1.1 v.1.2 v.2
  invFun:=unpack toRim onto
  left_inv:=by
    classical
    rintro ⟨⟨i,v⟩,b⟩
    by_cases h:v=first toRim onto i <;> simp [feed,unpack,h]
  right_inv:=by
    classical
    rintro ⟨(b|⟨i,v⟩),j⟩
    · simp [feed,unpack]
    · simp [feed,unpack,v.property]
noncomputable def perm (i:I) (b:Bool):Equiv.Perm (Fiber toRim i):=if b then Equiv.refl _ else turn toRim i
theorem named (q:((i:I)×Fiber toRim i)×Bool):name toRim onto ((physical toRim onto) q).1 ((physical toRim onto) q).2=
    (perm toRim q.1.1 q.2 q.1.2).val:=by
  classical
  obtain ⟨⟨i,v⟩,b⟩:=q
  change name toRim onto (feed toRim onto i v b).1 (feed toRim onto i v b).2=(perm toRim i b v).val
  by_cases h:v=first toRim onto i
  · subst v
    have eq:feed toRim onto i (first toRim onto i) b=⟨.inl b,i⟩:=by unfold feed; rw [dite_eq_left rfl]
    rw [eq]; cases b <;> rfl
  · have eq:feed toRim onto i v b=⟨.inr ⟨i,v,h⟩,b⟩:=by unfold feed; rw [dite_eq_right h]
    rw [eq]; cases b <;> rfl
#print axioms annulus_distinct
#print axioms named
end WellNestedWordProblem.RelativeSurfaceMaps.Rotation
