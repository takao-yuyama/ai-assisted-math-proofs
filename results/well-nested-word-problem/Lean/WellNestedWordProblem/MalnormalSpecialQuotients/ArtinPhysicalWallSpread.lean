import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralChamberCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralModel

/-! Separation of the physical elevations of a finite hyperplane
persists under further finite covers. Its form uses positive edge
origins and their actual Artin link cosets. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V Q : Type} {E : L → L → Prop} [Group Q]
variable (X : Local E V) (π : Artin E →* Q)

private def forgetEdge (e : Original (finiteCover X π)) : Original X :=
  ⟨(e.val.1,e.val.2.1.1,e.val.2.2.1),e.property.choose⟩

/-- A finite local cover carries each hyperplane to its original
hyperplane. The map remembers both orientations of every square. -/
def forgetWall : Hyperplane (finiteCover X π) → Hyperplane X :=
  Quot.map (forgetEdge X π) (by
    rintro p q ⟨label,a,comm,step | step⟩
    · exact ⟨label,a,comm,.inl ⟨step.1.choose,step.2.choose⟩⟩
    · exact ⟨label,a,comm,.inr ⟨step.1.choose,step.2.choose⟩⟩)

@[simp] theorem forgetWall_edge (a : L) {x y : V × Q} (e : (finiteCover X π).edge a x y) :
    forgetWall X π (wall (finiteCover X π) a e) = wall X a e.choose :=
  rfl

private theorem wall_congr {U : Type} (Y : Local E U) (a : L) {x x' y y' : U}
    (hx : x = x') (hy : y = y') (e : Y.edge a x y) (f : Y.edge a x' y') :
    wall Y a e = wall Y a f := by
  subst x'
  subst y'
  rfl

variable [Finite V]

/-- The finite label may agree on two nearby positive edges only
when their developed initial vertices represent the same physical
hyperplane. -/
def WallOriginsSeparate (o : V) (R : ℕ) : Prop :=
  ∀ (a : L) (x y : sites X o) (u v : V)
    (e : X.edge a (proj X o x) u) (f : X.edge a (proj X o y) v),
    wall X a e = wall X a f → dist E x.val y.val ≤ R →
      (QuotientGroup.mk x.val : Index E a) = QuotientGroup.mk y.val

theorem wall_origins_separate_refines [Finite Q] (o : V) (q : Q) (R : ℕ)
    (apart : WallOriginsSeparate X o R) :
    WallOriginsSeparate (finiteCover X π) (o,q) R := by
  intro a x y u v e f same close
  let x' : sites X o := ⟨x.val,(sites_finiteCover (X := X) π o q) ▸ x.property⟩
  let y' : sites X o := ⟨y.val,(sites_finiteCover (X := X) π o q) ▸ y.property⟩
  have read_x : proj X o x' = (proj (finiteCover X π) (o,q) x).1 :=
    proj_of_path X x' (transfer X π (reaches (finiteCover X π) (o,q) x)).1
  have read_y : proj X o y' = (proj (finiteCover X π) (o,q) y).1 :=
    proj_of_path X y' (transfer X π (reaches (finiteCover X π) (o,q) y)).1
  let e' : X.edge a (proj X o x') u.1 := by rw [read_x]; exact e.choose
  let f' : X.edge a (proj X o y') v.1 := by rw [read_y]; exact f.choose
  have same' : wall X a e' = wall X a f' := by
    have old := congrArg (forgetWall X π) same
    rw [forgetWall_edge,forgetWall_edge] at old
    exact (wall_congr X a read_x rfl e' e.choose).trans
      (old.trans (wall_congr X a read_y rfl f' f.choose).symm)
  exact apart a x' y' u.1 v.1 e' f' same' close

theorem wall_origins_separate_in_cover [Fintype L] (o : V) (R : ℕ) :
    ∃ N : FiniteIndexNormalSubgroup (Artin E),
      WallOriginsSeparate (finiteCover X (QuotientGroup.mk' N.toSubgroup)) (o,1) R := by
  obtain ⟨N,spread⟩ := spread_cover X R
  let ρ := QuotientGroup.mk' N.toSubgroup
  let Y := finiteCover X ρ
  refine ⟨N,?_⟩
  intro a x y u v e f same close
  have start (x : sites Y (o,1)) : (proj Y (o,1) x).2 = ρ x.val := by
    simpa only [one_mul] using (transfer X ρ (reaches Y (o,1) x)).2
  have liftOrigin {x : sites Y (o,1)} {u : V × (Artin E ⧸ N.toSubgroup)}
      (edge : Y.edge a (proj Y (o,1) x) u) : u.2 = ρ (x.val*gen E a) := by
    rw [edge_value X ρ a edge,start,map_mul]
  have source_x : proj Y (o,1) x = ((proj Y (o,1) x).1,ρ x.val) := Prod.ext rfl (start x)
  have source_y : proj Y (o,1) y = ((proj Y (o,1) y).1,ρ y.val) := Prod.ext rfl (start y)
  have dest_u : u = (u.1,ρ (x.val*gen E a)) := Prod.ext rfl (liftOrigin e)
  have dest_v : v = (v.1,ρ (y.val*gen E a)) := Prod.ext rfl (liftOrigin f)
  let ee : Y.edge a ((proj Y (o,1) x).1,ρ x.val) (u.1,ρ (x.val*gen E a)) := by
    rw [←source_x,←dest_u]
    exact e
  let ff : Y.edge a ((proj Y (o,1) y).1,ρ y.val) (v.1,ρ (y.val*gen E a)) := by
    rw [←source_y,←dest_v]
    exact f
  have same' := (wall_congr Y a source_x dest_u e ee).symm.trans
    (same.trans (wall_congr Y a source_y dest_v f ff))
  exact spread a x.val y.val _ _ _ _ ee ff same' close

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.wall_origins_separate_refines
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.wall_origins_separate_in_cover
