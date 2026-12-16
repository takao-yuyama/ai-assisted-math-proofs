import WNPlaneChart

/-! A genuine equality of two inputs in a linear chart yields a family
of four-point identities by trading the zeroth step for one coordinate
step. All powers and coordinates in the construction are nonnegative. -/
namespace WNPlane.Transversal
variable {r : ℕ} {Y : Type}

def FourPoints (F : Vec r→Y) (i : Fin r) (start h : ℕ) := ∀s : ℕ, ∃x y : Vec r,
  F x=F y ∧ F (x+h • axis i)=F (y+h • axis i) ∧
  (∀j, j < i → x j=y j) ∧ x i=start+s*h ∧ y i=x i+h

private theorem scaled {rep : Vec r→Vec r} {c : Chart rep} (k : ℕ) (a : c.periods) (i : Fin r) :
    (k • a).val.1 i=k*a.val.1 i := by
  let f : c.periods →+ ℕ := (atCoord i).comp ((AddMonoidHom.fst _ _).comp c.periods.subtype)
  exact (map_nsmul f k a).trans (smul_eq_mul _ _)

private theorem oriented {rep : Vec r→Vec r} (c : Chart rep) (n : ℕ) (u v : Fin r→Fin (n+1))
    (ne : u≠v) (out : (gridStep c n u).val.2=(gridStep c n v).val.2) :
    ∃ (u v : Fin r→Fin (n+1)) (i : Fin r), (gridStep c n u).val.2=(gridStep c n v).val.2 ∧
      (∀j, j < i → u j=v j) ∧ (u i).val<(v i).val := by
  have diff : toLex u≠toLex v := fun e => ne (congrArg ofLex e)
  rcases lt_or_gt_of_ne diff with lt|gt
  · obtain ⟨i,first,h⟩ := lt
    exact ⟨u,v,i,out,first,h⟩
  · obtain ⟨i,first,h⟩ := gt
    exact ⟨v,u,i,out.symm,first,h⟩

theorem progressions (F : Vec r→Y)
    (eqs : IsSemilinearSet {p : Vec r × Vec r | F p.1=F p.2})
    {d : ℕ} (growth : PolynomialImage F d) (dr : d<r) :
    ∃i t h, 0<h ∧ FourPoints F i t h := by
  obtain ⟨c,n,u,v,diff,eq⟩ := chart_collision F eqs growth dr
  obtain ⟨u,v,i,out,first,lt⟩ := oriented c n u v diff eq
  let D := c.step i
  let tau := D.val.1 i
  have tp : 0<tau := by
    change 0 < (c.step i).val.1 i
    rw [c.coordinates]
    simp [axis]; have := c.positive; omega
  let b := (v i).val-(u i).val
  have bp : 0<b := Nat.sub_pos_of_lt lt
  let jump := c.level*b
  let h := tau*jump
  have hp : 0<h := Nat.mul_pos tp (Nat.mul_pos c.positive bp)
  let A := tau • gridStep c n u
  let B := tau • gridStep c n v
  let low := (tau*b) • c.baseStep
  let high := (tau*b) • D
  have Aeq : A.val.2=B.val.2 := by
    let snd := (AddMonoidHom.snd (Vec r) (Vec r)).comp c.periods.subtype
    change snd (tau • gridStep c n u)=snd (tau • gridStep c n v)
    rw [map_nsmul,map_nsmul]
    exact congrArg (tau • ·) out
  have before {j} (ltj : j < i) : A.val.1 j=B.val.1 j := by
    dsimp only [A,B]
    rw [scaled,scaled,grid_input,grid_input,first _ ltj]
  have increase : B.val.1 i=A.val.1 i+h := by
    dsimp only [A,B]
    rw [scaled,scaled,grid_input,grid_input]
    have e : (v i).val=(u i).val+b := by dsimp [b]; omega
    rw [e]; dsimp [h,jump]; ring
  have axisShift : high.val.1 = low.val.1+h • axis i := by
    funext j
    dsimp only [high,low]
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,scaled,scaled]
    change tau*b*(c.step i).val.1 j=_
    rw [c.coordinates]
    dsimp [h,jump]; ring
  let point (w : c.periods) := c.origin.1+w.val.1
  have value_eq (l r' : c.periods) (e : l.val.2=r'.val.2) : F (point l)=F (point r') := by
    apply (representative_eq F _ _).mp
    rw [show point l=c.origin.1+l.val.1 from rfl,show point r'=c.origin.1+r'.val.1 from rfl,
      c.correct _ l.property,c.correct _ r'.property,e]
  let t := c.origin.1 i + A.val.1 i + low.val.1 i
  refine ⟨i,t,h,hp,?_⟩
  intro s
  let off := (s*jump) • D
  let x := point (off+A+low)
  let y := point (off+B+low)
  have changeAxis (q : c.periods) : point (off+q+high)=point (off+q+low)+h • axis i := by
    change c.origin.1+((off.val.1+q.val.1)+high.val.1)=(c.origin.1+((off.val.1+q.val.1)+low.val.1))+h • axis i
    rw [axisShift]; ac_rfl
  have ox : off.val.1 i=s*h := by
    dsimp only [off]; rw [scaled]; change s*jump*tau=s*(tau*jump); ring
  refine ⟨x,y,value_eq _ _ (by change (off.val.2+A.val.2)+_=(off.val.2+B.val.2)+_; rw [Aeq]),?_,?_,?_,?_⟩
  · rw [show x+h • axis i=point (off+A+high) from (changeAxis A).symm,
      show y+h • axis i=point (off+B+high) from (changeAxis B).symm]
    exact value_eq _ _ (by change (off.val.2+A.val.2)+_=(off.val.2+B.val.2)+_; rw [Aeq])
  · intro j less
    change c.origin.1 j+((off.val.1 j+A.val.1 j)+low.val.1 j)=c.origin.1 j+((off.val.1 j+B.val.1 j)+low.val.1 j)
    rw [before less]
  · change c.origin.1 i+((off.val.1 i+A.val.1 i)+low.val.1 i)=(c.origin.1 i + A.val.1 i + low.val.1 i)+s*h
    rw [ox]; omega
  · change c.origin.1 i+((off.val.1 i+B.val.1 i)+low.val.1 i)=(c.origin.1 i+((off.val.1 i+A.val.1 i)+low.val.1 i))+h
    rw [increase]; omega

#print axioms progressions
end WNPlane.Transversal
