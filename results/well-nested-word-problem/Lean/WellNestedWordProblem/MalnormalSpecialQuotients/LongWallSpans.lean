import WellNestedWordProblem.MalnormalSpecialQuotients.CommonWallCoordinates

/-! In a uniformly short test path containing sufficiently many
edges, one colour has two occurrences with widely separated
physical origins in its tree coordinate. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
variable {L : Type} (E : L → L → Prop)
noncomputable section

private theorem first_colour [DecidableEq L] (a : L) (w : Word L)
    (hasColour : 0 < (w.map Prod.fst).count a) :
    ∃ (p : Word L) (s : Bool) (r : Word L), w=p++(a,s)::r ∧ (p.map Prod.fst).count a=0 := by
  induction w with
  | nil => simp at hasColour
  | cons d r ih =>
    obtain ⟨b,s⟩ := d
    by_cases eq : b=a
    · subst b
      exact ⟨[],s,r,rfl,rfl⟩
    · have tail : 0 < (r.map Prod.fst).count a := by
        simpa [List.count_cons,eq,Ne.symm eq] using hasColour
      obtain ⟨p,t,q,wrote,avoid⟩ := ih tail
      exact ⟨(b,s)::p,t,q,by rw [List.cons_append,←wrote],
        by simp [eq,avoid]⟩

private theorem last_colour [DecidableEq L] (a : L) (w : Word L)
    (hasColour : 0 < (w.map Prod.fst).count a) :
    ∃ (p : Word L) (s : Bool) (r : Word L), w=p++(a,s)::r ∧ (r.map Prod.fst).count a=0 := by
  have seen : 0 < (w.reverse.map Prod.fst).count a := by simpa using hasColour
  obtain ⟨p,s,r,read,avoid⟩ := first_colour a w.reverse seen
  have reverse := congrArg List.reverse read
  refine ⟨r.reverse,s,p.reverse,?_,by simpa using avoid⟩
  simpa [List.reverse_append,List.append_assoc] using reverse

private theorem prefix_coordinate [DecidableEq L] (a : L) (x : Artin E) (p r : Word L)
    (short : Minimal E (p++r)) : coordDist E a x (x*eval E p)=(p.map Prod.fst).count a :=
  coordinate_count E a x (x*eval E p) p (by rw [inv_mul_cancel_left])
    (minimal_subword E [] p r short)

private theorem suffix_coordinate [DecidableEq L] (a : L) (x : Artin E) (p r : Word L)
    (short : Minimal E (p++r)) :
    coordDist E a (x*eval E p) (x*eval E (p++r))=(r.map Prod.fst).count a :=
  coordinate_count E a (x*eval E p) (x*eval E (p++r)) r
    (by rw [app_eval]; group)
    (minimal_subword E p r [] (by simpa only [List.append_nil] using short))

/-- If the chosen colour occurs more than `R+2` times, the
positive origins of its first and last occurrences have
coordinate distance greater than `R`. -/
theorem far_same_color_origins [DecidableEq L] (R : ℕ) (a : L) (x : Artin E)
    (w : Word L) (short : Minimal E w) (many : R+2 < (w.map Prod.fst).count a) :
    ∃ (p m r : Word L) (s t : Bool), w=p++[(a,s)]++m++[(a,t)]++r ∧
      R < coordDist E a (origin E a (x*eval E p) s)
        (origin E a (x*eval E (p++[(a,s)]++m)) t) := by
  obtain ⟨p,s,tail,split,first⟩ := first_colour a w (by omega)
  have tailHas : 0 < (tail.map Prod.fst).count a := by
    rw [split,List.map_append,List.count_append,List.map_cons,List.count_cons,first] at many
    simp at many
    omega
  obtain ⟨m,t,r,tailSplit,last⟩ := last_colour a tail tailHas
  let mid := p++[(a,s)]++m
  have eq : w=mid++[(a,t)]++r := by
    rw [split,tailSplit]
    simp only [mid,List.append_assoc,List.cons_append,List.nil_append]
  let u := origin E a (x*eval E p) s
  let v := origin E a (x*eval E mid) t
  have left : coordDist E a x u≤1 := by
    cases s with
    | true =>
      have spell : Minimal E (p++(a,true)::tail) := split ▸ short
      change coordDist E a x (x*eval E p)≤1
      rw [prefix_coordinate E a x p ((a,true)::tail) spell,first]
      omega
    | false =>
      have spell : Minimal E ((p++[(a,false)])++tail) := by
        rw [List.append_assoc,List.singleton_append,←split]
        exact short
      have rep : u=x*eval E (p++[(a,false)]) := by
        simp only [u,origin,app_eval,cons_eval,nil_eval,mul_one,mul_assoc]
        rfl
      rw [rep,prefix_coordinate E a x (p++[(a,false)]) tail spell]
      simp [first]
  have right : coordDist E a v (x*eval E w)≤1 := by
    cases t with
    | true =>
      have repr : w=mid++((a,true)::r) := by simpa only [List.append_assoc,List.singleton_append] using eq
      have min_ : Minimal E (mid++(a,true)::r) := repr ▸ short
      change coordDist E a (x*eval E mid) (x*eval E w)≤1
      rw [repr,suffix_coordinate E a x mid ((a,true)::r) min_]
      simp [last]
    | false =>
      have min_ : Minimal E ((mid++[(a,false)])++r) := eq ▸ short
      have atEnd : v=x*eval E (mid++[(a,false)]) := by
        simp only [v,origin,app_eval,cons_eval,nil_eval,mul_one,mul_assoc]
        rfl
      rw [atEnd,eq,suffix_coordinate E a x (mid++[(a,false)]) r min_,last]
      omega
  have count := coordinate_count E a x (x*eval E w) w (by rw [inv_mul_cancel_left]) short
  have lower₁ := coordinate_triangle E a x u v
  have lower₂ := coordinate_triangle E a x v (x*eval E w)
  refine ⟨p,m,r,s,t,eq,?_⟩
  change R < coordDist E a u v
  omega

/-- A word longer than the uniform bound must contain two
same-colour wall origins far apart in that coordinate. -/
theorem long_word_has_far_wall_origins [Fintype L] (R : ℕ) (x : Artin E) (w : Word L)
    (short : Minimal E w) (len : Fintype.card L*(R+2) < w.length) :
    ∃ (a : L) (p m r : Word L) (s t : Bool), w=p++[(a,s)]++m++[(a,t)]++r ∧
      R < coordDist E a (origin E a (x*eval E p) s)
        (origin E a (x*eval E (p++[(a,s)]++m)) t) := by
  classical
  have more : ∃ a : L, R+2 < (w.map Prod.fst).count a := by
    by_contra! small
    have h : ∑a : L, (w.map Prod.fst).count a ≤ ∑_a : L, (R+2) :=
      Finset.sum_le_sum fun a _ => small a
    have total := count_sum (w.map Prod.fst)
    rw [total,List.length_map,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    exact (Nat.not_le_of_lt len) (by simpa using h)
  obtain ⟨a,more⟩ := more
  obtain ⟨p,m,r,s,t,split,sep⟩ := far_same_color_origins E R a x w short more
  exact ⟨a,p,m,r,s,t,split,sep⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.long_word_has_far_wall_origins
