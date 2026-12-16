import WellNestedWordProblem.CubicalGeometry.DoubledWallSides
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCollarWallGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCosetWallFibers

/-! Developed Artin edges cross exactly the indicated native
wall. After subdivision the two halves cross its two banks,
and the doubled physical side system has finite point separators. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} {E : L→L→Prop}

def nativeArtinSign (w : PhysicalWall E) (x : Artin E) : Bool :=
  physicalSide E w.1 w.2 x

theorem native_artin_sign_changes_at_letter (w : PhysicalWall E) (x : Artin E) (a : L) (s : Bool) :
    nativeArtinSign w x≠nativeArtinSign w (x*letter E (a,s)) ↔
      w=⟨a,QuotientGroup.mk (origin E a x s)⟩ := by
  classical
  obtain ⟨b,c⟩ := w
  have hit : crossesPhysical E b c a s x ↔
      (⟨b,c⟩ : PhysicalWall E)=⟨a,QuotientGroup.mk (origin E a x s)⟩ := by
    constructor
    · rintro ⟨rfl,eq⟩
      exact congrArg (Sigma.mk a) eq.symm
    · intro same
      obtain ⟨eq,h⟩ := Sigma.mk.inj_iff.mp same
      subst b
      exact ⟨rfl,(eq_of_heq h).symm⟩
  change physicalSide E b c x≠physicalSide E b c (x*letter E (a,s)) ↔ _
  rw [physical_side_step,←hit]
  by_cases yes : crossesPhysical E b c a s x
  · rw [ite_eq_left yes]
    cases physicalSide E b c x <;> simp [yes]
  · simp [yes]

private def wallSequence (x : Artin E) : Word L→List (PhysicalWall E)
  | []=>[]
  | (a,s)::w=>⟨a,QuotientGroup.mk (origin E a x s)⟩::wallSequence (x*letter E (a,s)) w

private theorem separated_wall_occurs_in_reading (w : Word L) (x : Artin E) (p : PhysicalWall E)
    (change : nativeArtinSign p x≠nativeArtinSign p (x*eval E w)) : p∈wallSequence x w := by
  induction w generalizing x with
  | nil => exact (change (by simp [nil_eval])).elim
  | cons d tail ih =>
    obtain ⟨a,s⟩ := d
    rw [cons_eval,←mul_assoc] at change
    by_cases first : nativeArtinSign p x=nativeArtinSign p (x*letter E (a,s))
    · have later := ih _ (fun eq=>change (first.trans eq))
      exact List.mem_cons_of_mem _ later
    · exact List.mem_cons.mpr (.inl ((native_artin_sign_changes_at_letter p x a s).mp first))

theorem finitely_many_native_artin_separators (x y : Artin E) :
    (physicalSeparators (nativeArtinSign (E:=E)) x y).Finite := by
  obtain ⟨word,read,_,_⟩ := geodesic_word E x y
  have end_ : x*eval E word=y := by rw [read,mul_inv_cancel_left]
  exact (wallSequence x word).finite_toSet.subset (fun p h=>separated_wall_occurs_in_reading word x p
    (fun eq=>h (end_ ▸ eq)))

variable {X : Local E V} {o : V}

abbrev ArtinDevelopedEdge (X : Local E V) (o : V) := Σ a : L,DevelopedEdge X o a

def developedArtinSign (w : PhysicalWall E) (x : sites X o) : Bool := nativeArtinSign w x.val

theorem developed_artin_edge_crosses_its_wall (d : ArtinDevelopedEdge X o) :
    physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.2.initial d.2.terminal={d.2.physicalWall} := by
  ext w
  change nativeArtinSign w d.2.initial.val≠nativeArtinSign w d.2.terminal.val ↔ _
  rw [d.2.advance,←show letter E (d.1,true)=gen E d.1 from rfl,
    native_artin_sign_changes_at_letter]
  rfl

theorem developed_artin_doubled_first_half (d : ArtinDevelopedEdge X o) :
    physicalSeparators (doubledSide (developedArtinSign (X:=X) (o:=o))
      (fun e : ArtinDevelopedEdge X o=>e.2.initial) (fun e=>e.2.terminal))
      (.inl d.2.initial) (.inr d)={(d.2.physicalWall,true)} :=
  doubled_first_half_crosses _ _ _ d _ (developed_artin_edge_crosses_its_wall d)

theorem developed_artin_doubled_second_half (d : ArtinDevelopedEdge X o) :
    physicalSeparators (doubledSide (developedArtinSign (X:=X) (o:=o))
      (fun e : ArtinDevelopedEdge X o=>e.2.initial) (fun e=>e.2.terminal))
      (.inr d) (.inl d.2.terminal)={(d.2.physicalWall,false)} :=
  doubled_second_half_crosses _ _ _ d _ (developed_artin_edge_crosses_its_wall d)

theorem developed_artin_doubled_separators_finite (x y : sites X o⊕ArtinDevelopedEdge X o) :
    (physicalSeparators (doubledSide (developedArtinSign (X:=X) (o:=o))
      (fun e : ArtinDevelopedEdge X o=>e.2.initial) (fun e=>e.2.terminal)) x y).Finite :=
  doubled_wall_separators_finite _ _ _ (fun u v=>finitely_many_native_artin_separators u.val v.val) x y

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_artin_doubled_first_half
