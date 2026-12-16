import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallVertices

/-! An Artin unit step between two origins of a wall carrier is
an actual edge at that cut phase, in a direction commuting with
the retained wall direction. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

variable {L V : Type} {E : L → L → Prop}

theorem singleton_positive_minimal (a : L) : Minimal E [(a,true)] := by
  apply minimal_of_reduced E 1
  intro b
  by_cases same : b = a
  · subst b
    simp only [trace]
    exact FreeGroup.IsReduced.singleton
  · simp only [trace,ite_eq_right same]
    exact FreeGroup.IsReduced.nil

/-- A path whose reading is a positive generator has the same
endpoints as an actual positive edge. -/
theorem positive_edge_of_path (X : Local E V) (a : L) {x y : V} (p : Path X x (gen E a) y) :
    X.edge a x y := by
  obtain ⟨w,read,path⟩ := spell X p
  have eq : eval E [(a,true)] = eval E w := by
    rw [read,cons_eval,nil_eval,mul_one]
    rfl
  cases any_shortest X path (singleton_positive_minimal a) eq with
  | cons _ edge tail =>
    cases tail
    exact edge

end WellNestedWordProblem.MalnormalSpecialQuotients.Development

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}

/-- Two adjacent origins of a black label are joined by an actual
uncut link edge at the two specified parity sheets. -/
theorem wall_origin_positive_edge (b : EdgeCarrierLabel (D := D) (t := t) o a)
    (x y : sites X o) (hx : x ∈ edgeCarrier o a b) (hy : y ∈ edgeCarrier o a b)
    (k : L) (read : y.val = x.val*gen E k) :
    ∃ edge : (cover X).edge k (proj X o x,CutLocal.sheet X o x) (proj X o y,CutLocal.sheet X o y),
      axisOf edge ∉ D ∧ ArtinWords.link E (color X a) k := by
  have disp : x.val⁻¹*y.val = gen E k := by rw [read,inv_mul_cancel_left]
  have cut : CutLocal.same X (D : Set (Hyperplane X)) o x y := Quotient.exact (hx.1.trans hy.1.symm)
  have cut_path : Path (CutLocal.cut X (D : Set (Hyperplane X))) (proj X o x) (gen E k) (proj X o y) := by
    change Path (CutLocal.cut X (D : Set (Hyperplane X))) (proj X o x) (x.val⁻¹*y.val) (proj X o y) at cut
    exact disp ▸ cut
  have step := positive_edge_of_path _ k cut_path
  have in_cover := positive_edge_of_path _ k (disp ▸ CutLocal.between_sheet X o x y)
  have same : axisOf in_cover = wall X k step.choose := rfl
  have belong : x.val⁻¹*y.val ∈ linkGroup E (color X a) := QuotientGroup.eq.mp (hx.2.trans hy.2.symm)
  have word : eval E [(k,true)] = x.val⁻¹*y.val := by rw [disp,cons_eval,nil_eval,mul_one]; rfl
  have support := supported E (ArtinWords.link E (color X a)) [(k,true)] (singleton_positive_minimal k)
    (word.symm ▸ belong)
  have off : axisOf in_cover ∉ D := by
    intro h
    apply step.choose_spec
    change wall X k step.choose ∈ D
    rwa [←same]
  exact ⟨in_cover,off,support _ List.mem_cons_self⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_origin_positive_edge
