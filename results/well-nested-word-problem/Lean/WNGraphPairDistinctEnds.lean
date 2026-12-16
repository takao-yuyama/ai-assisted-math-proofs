import WNGraphPairChangeOfMarking
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E F:Type} [DecidableEq E] [DecidableEq F]

namespace TreeRay
omit [DecidableEq F] in
theorem through (x:FreeGroup E) (nx:x≠1) : ∃r:TreeRay E,vertex r (FreeGroup.norm x)=x := by
  let w:=x.toWord
  have pos:0<w.length:=List.length_pos_iff.mpr (mt FreeGroup.toWord_eq_nil_iff.mp nx)
  let j (i:ℕ):Fin w.length:=⟨min i (w.length-1),by omega⟩
  let d (i:ℕ):Direction E:=w.get (j i)
  have follows (i:ℕ):d (i+1)≠opposite (d i) := by
    by_cases small:i+1<w.length
    · have ix (k:ℕ) (hk:k<w.length):d k=w[k]:=by simp [d,j,Nat.min_eq_left (show k≤w.length-1 by omega)]
      rw [ix _ small,ix i (by omega)]
      have red:FreeGroup.IsReduced w:=FreeGroup.isReduced_toWord
      have order:=List.isChain_iff_getElem.mp red i small
      intro eq
      have fst: w[i].1=w[i+1].1:=(congrArg Prod.fst eq).symm
      have snd:=order fst
      have flipped:w[i+1].2= !w[i].2:=congrArg Prod.snd eq
      rw [←snd] at flipped
      cases hh:w[i].2 <;> simp [hh] at flipped
    · have eq:d (i+1)=d i := by
        apply congrArg w.get
        apply Fin.ext
        simp only [j]
        omega
      rw [eq]; exact (opposite_ne _).symm
  let r:TreeRay E:=⟨d,follows⟩
  have pref:prefixWord r w.length=w := by
    calc
      _ = List.ofFn w.get := by
        apply congrArg (fun f:Fin w.length→Direction E=>List.ofFn f)
        funext k
        exact congrArg w.get (Fin.ext (by simp [j,Nat.min_eq_left (show k.val≤w.length-1 by omega)]))
      _ = _ := List.ofFn_get w
  exact ⟨r,by change FreeGroup.mk (prefixWord r w.length)=x; rw [pref]; exact FreeGroup.mk_toWord⟩

/-- Both sides of a genuine basis partition occur beyond every
radius in every finite free marking, hence also on actual based rays. -/
theorem both_colors [Finite E] [Finite F] (φ:FreeGroup E≃*FreeGroup F) (b:F→Bool)
    (a:F) (R:ℕ) (bound:∀x:FreeGroup E,R≤FreeGroup.norm x → ∀d,firstSide b (φ (x*letter d))=firstSide b (φ x)) :
    ∃r:TreeRay E,firstSide b (φ (vertex r R))=b a := by
  obtain ⟨K,_,k⟩:=lipschitz φ.toMonoidHom
  let n:=K*R+1
  let y:FreeGroup F:=FreeGroup.of a^n
  let x:=φ.symm y
  have target:FreeGroup.norm y=n:=FreeGroup.norm_of_pow a n
  have grows:n≤K*FreeGroup.norm x := by simpa [x,target] using k x
  have large:R<FreeGroup.norm x := by
    by_contra! le
    have bad:=Nat.mul_le_mul_left K le
    dsimp [n] at grows; omega
  have nx:x≠1:=by intro eq; simp [eq] at large
  obtain ⟨r,hit⟩:=through x nx
  have stable:=(eventual_color (fun z=>firstSide b (φ z)) R bound).1 r (FreeGroup.norm x) large.le
  rw [hit] at stable
  refine ⟨r,stable.symm.trans ?_⟩
  change firstSide b (φ (φ.symm y))=_
  rw [φ.apply_symm_apply]
  simp [firstSide,y,FreeGroup.toWord_of_pow,n,List.replicate_succ]

end TreeRay
end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.TreeRay.both_colors
