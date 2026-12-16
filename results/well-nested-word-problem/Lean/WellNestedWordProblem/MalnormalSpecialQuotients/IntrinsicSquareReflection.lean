import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSignedUnit
import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBasedCarrierModel

/-! A finite cover with no nontrivial short deck move reflects
commutation of distinct intrinsic wall labels whenever their
square is visible in the boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} (X : Local E V)

theorem refined_directed_step {a : Hyperplane X} {x y : V} {s : Bool}
    (h : step (refined X) s a x y) : refineStep X s a x y := by
  cases s <;> exact h

private theorem direction_forgets_wall {a b : Hyperplane X} {x y z : V} {s : Bool}
    (ha : refineStep X s a x y) (hb : refineStep X s b x z) (eq : color X a=color X b) :
    a=b := by
  obtain ⟨u,readU⟩ := ha
  obtain ⟨v,readV⟩ := hb
  have done (l k : L) (same : l=k) (p : step X s l x y) (q : step X s k x z) :
      crossed X s l x y p=crossed X s k x z q := by
    subst k
    cases s
    · have eq := (X.injective_edges l).prev p q
      subst z
      rfl
    · have eq := (X.injective_edges l).next p q
      subst z
      rfl
  exact readU.symm.trans ((done _ _ eq u v).trans readV)

private theorem flip_refined_direction {a : Hyperplane X} {x y : V} {s : Bool}
    (ed : refineStep X s a x y) : refineStep X (!s) a y x := by
  cases s <;> exact ed

private theorem follow_letter {x y z : V} {g : Artin E} (p : Path X x g y) {a : L} {s : Bool}
    (q : step X s a y z) : Path X x (g*letter E (a,s)) z := by
  cases s
  · exact p.minus a q
  · exact p.plus a q

private theorem letter_size_le (d : L × Bool) : size E (letter E d)≤1 := by
  simpa only [cons_eval,nil_eval,mul_one,List.length_singleton] using size_le E [d]

theorem intrinsic_commutation_reflected_by_short_loops
    (short : ∀ {x : V} {g : Artin E}, Path X x g x → size E g≤4 → g=1)
    {a b : Hyperplane X} (ne : a≠b) {s t : Bool} {x y z w : V}
    (xy : step (refined X) s a x y) (yz : step (refined X) t b y z)
    (xw : step (refined X) t b x w) (wz : step (refined X) s a w z) :
    ArtinWords.link (adj X) a b := by
  have p := refined_directed_step X xy
  have q := refined_directed_step X yz
  have r := refined_directed_step X xw
  have s' := refined_directed_step X wz
  have diff : color X a≠color X b := by
    intro eq
    by_cases same : s=t
    · subst t
      exact ne (direction_forgets_wall X p r eq)
    · have flip : (!s)=t := by cases s <;> cases t <;> simp_all
      exact ne (direction_forgets_wall X (flip ▸ flip_refined_direction X p) q eq)
  let d : L × Bool := (color X a,s)
  let e : L × Bool := (color X b,t)
  let A := letter E d
  let B := letter E e
  have eq : A*B=B*A := by
    have route := follow_letter X (follow_letter X (follow_letter X
      (follow_letter X (Path.nil x) p.choose) q.choose)
      (step_reverse X d s'.choose)) (step_reverse X e r.choose)
    change Path X x (1*A*B*letter E (d.1,!d.2)*letter E (e.1,!e.2)) x at route
    rw [one_mul,signed_inv,signed_inv] at route
    change Path X x (A*B*A⁻¹*B⁻¹) x at route
    have lenA : size E A≤1 := letter_size_le d
    have lenB : size E B≤1 := letter_size_le e
    have lenAB := size_mul E A B
    have lenABA := size_mul E (A*B) A⁻¹
    have len := size_mul E (A*B*A⁻¹) B⁻¹
    rw [size_inv E B] at len
    rw [size_inv] at lenABA
    have triv := short route (by omega)
    calc
      A*B = (A*B*A⁻¹*B⁻¹)*(B*A) := by group
      _ = B*A := by rw [triv,one_mul]
  have oneDiff : A≠B := fun h=>diff (congrArg Prod.fst (letter_injective E h))
  have nontrivial : (1 : Artin E)≠A*B := by
    intro bad
    have inv : B=A⁻¹ := by
      calc
        B = A⁻¹*(A*B) := by rw [inv_mul_cancel_left]
        _ = A⁻¹ := by rw [←bad,mul_one]
    have asLetter : letter E e=letter E (d.1,!d.2) := inv.trans (signed_inv E d.1 d.2).symm
    exact diff (congrArg Prod.fst (letter_injective E asLetter)).symm
  have stepAB : Step E A (A*B) := ⟨e,rfl⟩
  have stepBA : Step E B (A*B) := ⟨d,eq⟩
  obtain ⟨d',e',comm,hA,hB,_,_⟩ := metric_square_letters E
    (a:=1) (b:=A) (c:=B) (d:=A*B) ⟨d,(one_mul _).symm⟩ stepAB ⟨e,(one_mul _).symm⟩ stepBA
    nontrivial oneDiff
  rw [one_mul] at hA hB
  rw [←letter_injective E hA,←letter_injective E hB] at comm
  exact comm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} [Finite V]
variable (X : Local E V) (o : V) {J N : Subgroup (Artin E)} [N.Normal]
variable {A : Set (Development.sites X o)} (P : PreferredBasedCarrierModel X o J A)

theorem preferred_boundary_has_no_short_original_loops
    (below : J≤N) (short : ∀ g∈N, size E g≤4 → g=1)
    {x : P.model.W} {g : Artin E} (loop : Path P.model.Y x g x) (len : size E g≤4) : g=1 := by
  have localPath {x y : P.model.W} {g : Artin E} (p : Path P.model.Y x g y) :
      Path (basedModel X J) (P.model.vertex x) g (P.model.vertex y) := by
    induction p with
    | nil => exact .nil _
    | plus a _ ed ih => exact ih.plus a (P.model.map_edge a ed)
    | minus a _ ed ih => exact ih.minus a (P.model.map_edge a ed)
  obtain ⟨_,read⟩ := project_path (localPath loop)
  have fix : g • (P.model.vertex x).2=(P.model.vertex x).2 := by
    have eq := congrArg (g • ·) read.symm
    simpa only [smul_inv_smul] using eq.symm
  obtain ⟨h,hRep⟩ := Quotient.mk_surjective (P.model.vertex x).2
  rw [←hRep] at fix
  have member : h⁻¹*(g*h)∈J := QuotientGroup.eq.mp (show
    (QuotientGroup.mk h : Artin E⧸J)=QuotientGroup.mk (g*h) from fix.symm)
  have back := Subgroup.Normal.conj_mem (inferInstance : N.Normal) (h⁻¹*(g*h)) (below member) h
  have eq : h*(h⁻¹*(g*h))*h⁻¹=g := by group
  exact short g (show g∈N by rwa [←eq]) len

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.intrinsic_commutation_reflected_by_short_loops
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preferred_boundary_has_no_short_original_loops
