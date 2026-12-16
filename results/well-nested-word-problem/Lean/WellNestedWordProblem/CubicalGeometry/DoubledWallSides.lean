import WellNestedWordProblem.CubicalGeometry.CoarsenedWallAction

/-! On the subdivision of an edge that crosses a native wall,
the first and second halves cross different copies of that wall.
The doubled signs are still locally finite, and their difference
is equivariant even for actions that switch the names of sides. -/
namespace WellNestedWordProblem.Geometry.Walls

noncomputable section

variable {V W I : Type} (side : W→V→Bool)
variable (first last : I→V)

def doubledSite (s : Bool) : V⊕I→V :=
  Sum.elim id (if s then last else first)

def doubledSide (w : W×Bool) (x : V⊕I) : Bool :=
  side w.1 (doubledSite first last w.2 x)

theorem doubled_wall_separators_finite
    (finite : ∀ x y,(physicalSeparators side x y).Finite) (x y : V⊕I) :
    (physicalSeparators (doubledSide side first last) x y).Finite := by
  have each (s : Bool) := (finite (doubledSite first last s x) (doubledSite first last s y)).image
    (fun w=> (w,s))
  refine ((each true).union (each false)).subset ?_
  rintro ⟨w,s⟩ belongs
  cases s
  · exact Or.inr ⟨w,belongs,rfl⟩
  · exact Or.inl ⟨w,belongs,rfl⟩

theorem doubled_first_half_crosses (e : I) (w : W)
    (single : physicalSeparators side (first e) (last e)={w}) :
    physicalSeparators (doubledSide side first last) (.inl (first e)) (.inr e)={(w,true)} := by
  ext p
  obtain ⟨v,b⟩ := p
  cases b
  · change (side v (first e)≠side v (first e)) ↔ (v,false)∈({(w,true)} : Set (W×Bool))
    simp
  · change v∈physicalSeparators side (first e) (last e) ↔ (v,true)∈({(w,true)} : Set (W×Bool))
    rw [single]
    simp

theorem doubled_second_half_crosses (e : I) (w : W)
    (single : physicalSeparators side (first e) (last e)={w}) :
    physicalSeparators (doubledSide side first last) (.inr e) (.inl (last e))={(w,false)} := by
  ext p
  obtain ⟨v,b⟩ := p
  cases b
  · change v∈physicalSeparators side (first e) (last e) ↔ (v,false)∈({(w,false)} : Set (W×Bool))
    rw [single]
    simp
  · change (side v (last e)≠side v (last e)) ↔ (v,true)∈({(w,false)} : Set (W×Bool))
    simp

variable {G : Type} [Group G] [MulAction G V] [MulAction G W] [MulAction G I]

theorem doubled_side_changes_naturally
    (moveFirst : ∀ (g : G) e,first (g • e)=g • first e) (moveLast : ∀ (g : G) e,last (g • e)=g • last e)
    (changes : ∀ (g : G) w x y,side (g • w) (g • x)≠side (g • w) (g • y) ↔ side w x≠side w y)
    (g : G) (w : W×Bool) (x y : V⊕I) :
    doubledSide side first last (g • w.1,w.2) (Sum.map (g • ·) (g • ·) x)≠
      doubledSide side first last (g • w.1,w.2) (Sum.map (g • ·) (g • ·) y) ↔
      doubledSide side first last w x≠doubledSide side first last w y := by
  have equiv (b : Bool) (z : V⊕I) :
      doubledSite first last b (Sum.map (g • ·) (g • ·) z)=g • doubledSite first last b z := by
    cases z with
    | inl q => rfl
    | inr e =>
      cases b
      · exact moveFirst g e
      · exact moveLast g e
  unfold doubledSide
  rw [equiv w.2 x,equiv w.2 y]
  exact changes g w.1 _ _

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.doubled_first_half_crosses
