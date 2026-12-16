import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalChains

/-! Completion preserves commuting squares. The four choices of
directions at a corner are the fullness condition on the link of a
cubical local isometry to a Salvetti complex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open Relation Function
variable {V:Type} {R S:V→V→Prop}

def Corners (R S:V→V→Prop) : Prop :=
  ∀{x y z},R x y → S x z → ∃t,S y t ∧ R z t

structure Independent (R S:V→V→Prop) : Prop where
  pp : Corners R S
  np : Corners (swap R) S
  pn : Corners R (swap S)
  nn : Corners (swap R) (swap S)

private theorem lift_path (corners:Corners (swap R) S) {x y z:V} (path:ReflTransGen R y x)
    (edge:S x z) : ∃t,S y t ∧ ReflTransGen R t z := by
  induction path generalizing z with
  | refl => exact ⟨_,edge,.refl⟩
  | tail _ last ih =>
    obtain ⟨w,ew,step⟩:=corners last edge
    obtain ⟨t,ey,p⟩:=ih ew
    exact ⟨t,ey,p.tail step⟩

theorem completed_corner (ind:Independent R S) {x y z:V} (right:Completed R x y) (up:S x z) :
    ∃t,S y t ∧ Completed R z t := by
  rcases right with old|⟨stop,start,p⟩
  · obtain ⟨t,vertical,horizontal⟩:=ind.pp old up
    exact ⟨t,vertical,Or.inl horizontal⟩
  · obtain ⟨t,side,path⟩:=lift_path ind.np p up
    refine ⟨t,side,Or.inr ⟨?_,?_,path⟩⟩
    · intro w e
      obtain ⟨v,_,old⟩:=ind.pn e up
      exact stop v old
    · intro w e
      obtain ⟨v,_,old⟩:=ind.nn e side
      exact start v old

theorem rotated_preserves [Finite V] (h:PartialBijection R) (ind:Independent R S) {x y:V} (e:S x y) :
    S (rotation h x) (rotation h y) := by
  obtain ⟨t,side,closed⟩:=completed_corner ind (rotated h x) e
  exact (rotation_eq h closed).symm ▸ side

private theorem symm_rotation [Finite V] (h:PartialBijection R) (x:V) :
    (rotation h).symm x=rotation h.reverse x := by
  have c:=completed_reverse (rotated h ((rotation h).symm x))
  rw [Equiv.apply_symm_apply] at c
  exact (rotation_eq h.reverse c).symm

theorem completed_map (f:Equiv.Perm V) (forward:∀{a b},S a b→S (f a) (f b))
    (back:∀{a b},S a b→S (f.symm a) (f.symm b)) {x y:V} (p:Completed S x y) :
    Completed S (f x) (f y) := by
  rcases p with old|⟨stop,start,path⟩
  · exact Or.inl (forward old)
  · refine Or.inr ⟨fun z e=>stop (f.symm z) (by simpa using back e),
        fun z e=>start (f.symm z) (by simpa using back e),?_⟩
    clear stop start
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail (forward edge)

theorem rotations_commute [Finite V] (hr:PartialBijection R) (hs:PartialBijection S) (ind:Independent R S) :
    Commute (rotation hr) (rotation hs) := by
  apply Equiv.ext
  intro x
  have reverse : Independent (swap R) S := ⟨ind.np,ind.pp,ind.nn,ind.pn⟩
  have back {u v:V} (e:S u v) : S ((rotation hr).symm u) ((rotation hr).symm v) := by
    rw [symm_rotation,symm_rotation]
    exact rotated_preserves hr.reverse reverse e
  exact (rotation_eq hs (completed_map (S:=S) (rotation hr) (fun e=>rotated_preserves hr ind e) (fun e=>back e) (rotated hs x))).symm

#print axioms rotations_commute
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

