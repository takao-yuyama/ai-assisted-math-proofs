import WellNestedWordProblem.CubicalGeometry.PartialChamberSheets

/-! A cut of a finite Boolean cube which changes along at most
one incident edge at every vertex either is constant or cuts a
single full coordinate direction. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

variable {I : Type} [DecidableEq I]

def flipCoordinate (i : I) (x : I→Bool) : I→Bool := Function.update x i !(x i)

theorem flip_coordinate_involutive (i : I) (x : I→Bool) :
    flipCoordinate i (flipCoordinate i x)=x := by
  funext j
  by_cases h : j=i
  · subst j
    simp [flipCoordinate]
  · simp [flipCoordinate,Function.update_of_ne h]

theorem flip_coordinates_commute {i j : I} (different : i≠j) (x : I→Bool) :
    flipCoordinate i (flipCoordinate j x)=flipCoordinate j (flipCoordinate i x) := by
  funext q
  by_cases hi : q=i
  · subst q
    simp [flipCoordinate,Function.update_of_ne different]
  · by_cases hj : q=j
    · subst q
      simp [flipCoordinate,Function.update_of_ne hi]
    · simp [flipCoordinate,Function.update_of_ne hi,Function.update_of_ne hj]

private theorem flip_coordinate_agrees {x y : I→Bool} {i : I} (different : x i≠y i) :
    flipCoordinate i x i=y i := by
  cases hx : x i <;> cases hy : y i <;> simp_all [flipCoordinate]

theorem cube_flip_closed_between [Fintype I] (P : (I→Bool)→Prop) (y : I→Bool)
    (step : ∀ x i,x i≠y i → P x → P (flipCoordinate i x)) {x : I→Bool} (start : P x) : P y := by
  let differences (z : I→Bool) := Finset.univ.filter fun i=>z i≠y i
  have reach (n : ℕ) (z : I→Bool) (count : (differences z).card=n) (atZ : P z) : P y := by
    induction n using Nat.strong_induction_on generalizing z with
    | h n ih =>
      by_cases same : z=y
      · exact same ▸ atZ
      · obtain ⟨i,changed⟩ : ∃ i,z i≠y i := by
          by_contra! equal
          exact same (funext equal)
        have member : i∈differences z := by simp [differences,changed]
        have erase : differences (flipCoordinate i z)=(differences z).erase i := by
          ext j
          by_cases h : j=i
          · subst j
            simp [differences,flip_coordinate_agrees changed]
          · simp [differences,flipCoordinate,h]
        have fewer : (differences (flipCoordinate i z)).card<n := by
          rw [erase,Finset.card_erase_of_mem member,count]
          have positive := Finset.card_pos.mpr (⟨i,member⟩ : (differences z).Nonempty)
          omega
        exact ih _ fewer _ rfl (step z i changed atZ)
  exact reach _ x rfl start

theorem boolean_cube_matching_cut [Fintype I] (b : (I→Bool)→Bool)
    (oneChange : ∀ x i j,i≠j → b (flipCoordinate i x)≠b x → b (flipCoordinate j x)=b x) :
    (∀ x y,b x=b y) ∨ ∃ i : I,∀ x y,b x=b y ↔ x i=y i := by
  classical
  by_cases hasChange : ∃ x i,b (flipCoordinate i x)≠b x
  · obtain ⟨o,i,initial⟩ := hasChange
    have propagate (x : I→Bool) (j : I) (hi : b (flipCoordinate i x)≠b x) :
        b (flipCoordinate i (flipCoordinate j x))≠b (flipCoordinate j x) := by
      by_cases same : i=j
      · subst j
        rw [flip_coordinate_involutive]
        exact hi.symm
      · have back : b (flipCoordinate i (flipCoordinate i x))≠b (flipCoordinate i x) := by
          rw [flip_coordinate_involutive]
          exact hi.symm
        rw [flip_coordinates_commute same,oneChange _ _ _ same hi,oneChange _ _ _ same back]
        exact hi
    have changes (x : I→Bool) : b (flipCoordinate i x)≠b x :=
      cube_flip_closed_between (fun z=>b (flipCoordinate i z)≠b z) x
        (fun z j _=>propagate z j) initial
    have fixed (x y : I→Bool) (xy : x i=y i) : b x=b y := by
      have keep : b x=b y ∧ y i=y i :=
        cube_flip_closed_between (fun z=>b x=b z ∧ z i=y i) y (x:=x) (by
          intro z j changed h
          have other : i≠j := by
            intro eq
            exact changed (eq ▸ h.2)
          exact ⟨h.1.trans (oneChange z i j other (changes z)).symm,
            by simpa only [flipCoordinate,Function.update_of_ne other] using h.2⟩) ⟨rfl,xy⟩
      exact keep.1
    refine Or.inr ⟨i,fun x y=>⟨?_,fixed x y⟩⟩
    intro xy
    by_contra ne
    exact changes x ((fixed (flipCoordinate i x) y (flip_coordinate_agrees ne)).trans xy.symm)
  · have noChange (z : I→Bool) (j : I) : b (flipCoordinate j z)=b z := by
      by_contra different
      exact hasChange ⟨z,j,different⟩
    exact Or.inl (fun x y=>cube_flip_closed_between (fun z=>b x=b z) y
      (fun z j _ known=>known.trans (noChange z j).symm) rfl)

end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.boolean_cube_matching_cut
