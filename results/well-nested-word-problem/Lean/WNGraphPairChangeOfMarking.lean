import WNGraphPairRayPrefixes
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E F:Type} [DecidableEq E] [DecidableEq F]

def firstSide (b:E→Bool) (x:FreeGroup E):Bool := x.toWord.head?.elim false (fun d=>b d.1)

omit [DecidableEq F] in
theorem norm_letter (d:Direction E):FreeGroup.norm (letter d)=1 := by
  rcases d with ⟨i,s⟩; cases s <;> simp [letter]

omit [DecidableEq F] in
theorem head_after_letter (x:FreeGroup E) (d:Direction E) (far:2≤FreeGroup.norm x) :
    (x*letter d).toWord.head?=x.toWord.head? := by
  rw [←mk_letter,FreeGroup.toWord_mul_mk_eq]
  change 2≤x.toWord.length at far
  cases eq:x.toWord with
  | nil => simp [eq] at far
  | cons h t =>
    cases t with
    | nil => simp [eq] at far
    | cons k l => split <;> simp [List.concat_eq_append]

omit [DecidableEq F] in
theorem head_after_word (x:FreeGroup E) (w:List (Direction E)) (far:w.length<FreeGroup.norm x) :
    (x*eval w).toWord.head?=x.toWord.head? := by
  induction w generalizing x with
  | nil => simp [eval]
  | cons d ds ih =>
    have reverse:FreeGroup.norm x≤FreeGroup.norm (x*letter d)+1 := by
      simpa [norm_letter] using FreeGroup.norm_mul_le (x*letter d) (letter d)⁻¹
    simp only [List.length_cons] at far
    rw [eval_cons,←mul_assoc,ih _ (by omega),head_after_letter _ _ (by omega)]

omit [DecidableEq F] in
theorem head_after (x y:FreeGroup E) (far:FreeGroup.norm y<FreeGroup.norm x) :
    (x*y).toWord.head?=x.toWord.head? := by
  have h:=head_after_word x y.toWord far
  rwa [←mk_eval,FreeGroup.mk_toWord] at h

/-- Substituting finitely many generator words is Lipschitz for the
ordinary reduced length. The constant also controls inverse letters. -/
theorem lipschitz [Finite E] (f:FreeGroup E→*FreeGroup F):
    ∃K:ℕ,0<K ∧ ∀x,FreeGroup.norm (f x)≤K*FreeGroup.norm x := by
  classical
  let _ : Fintype E:=Fintype.ofFinite _
  let K:=Finset.univ.sup (fun d:Direction E=>FreeGroup.norm (f (letter d)))+1
  have bound (d:Direction E):FreeGroup.norm (f (letter d))≤K :=
    Nat.le_succ_of_le (Finset.le_sup (f:=fun e:Direction E=>FreeGroup.norm (f (letter e))) (Finset.mem_univ d))
  have onWord (w:List (Direction E)):FreeGroup.norm (f (eval w))≤K*w.length := by
    induction w with
    | nil => simp [eval]
    | cons d ds ih =>
      rw [eval_cons,map_mul,List.length_cons,Nat.mul_add,Nat.mul_one]
      have le:=FreeGroup.norm_mul_le (f (letter d)) (f (eval ds))
      have g:=bound d
      omega
  refine ⟨K,Nat.succ_pos _,fun x=>?_⟩
  have h:=onWord x.toWord
  rwa [←mk_eval,FreeGroup.mk_toWord] at h

/-- The first-factor colour in any finite free marking has finite
edge boundary in the original marking. -/
theorem marking_cut [Finite E] [Finite F] (φ:FreeGroup E≃*FreeGroup F) (b:F→Bool) :
    ∃R:ℕ,∀x:FreeGroup E,R≤FreeGroup.norm x → ∀d,firstSide b (φ (x*letter d))=firstSide b (φ x) := by
  obtain ⟨K,_,k⟩:=lipschitz φ.toMonoidHom
  obtain ⟨J,_,j⟩:=lipschitz φ.symm.toMonoidHom
  refine ⟨J*K+1,fun x hx d=>?_⟩
  have lower:FreeGroup.norm x≤J*FreeGroup.norm (φ x):=by simpa using j (φ x)
  have upper:FreeGroup.norm (φ (letter d))≤K:=by simpa [norm_letter] using k (letter d)
  have far:FreeGroup.norm (φ (letter d))<FreeGroup.norm (φ x) := by
    by_contra! no
    have both:=Nat.mul_le_mul_left J (no.trans upper)
    omega
  simp only [firstSide,map_mul,head_after _ _ far]

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.marking_cut
