import WNSurfaceGraphNielsen
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
variable {I G H:Type} [Group G] [Group H]

theorem uses_cons (a:Lit I) (w:Word I) (i:I) : uses (a::w) i ↔ i=a.1 ∨ uses w i := by
  constructor
  · rintro ⟨s,h⟩; rcases List.mem_cons.mp h with h|h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr ⟨s,h⟩
  · rintro (rfl|⟨s,h⟩)
    · exact uses_mem (List.mem_cons_self ..)
    · exact ⟨s,List.mem_cons_of_mem a h⟩

theorem uses_apart (a:Lit I) (L R:Word I) (i:I) :
    uses (a::(L++flip a::R)) i ↔ i=a.1 ∨ uses L i ∨ uses R i := by
  simp only [uses_cons,uses_append,flip]; tauto

theorem uses_cross (a b:Lit I) (L M N P:Word I) (i:I) :
    uses (a::(L++b::(M++flip a::(N++flip b::P)))) i ↔ i=a.1 ∨ i=b.1 ∨ uses (N++M++L++P) i := by
  simp only [uses_cons,uses_append,flip]; tauto

noncomputable def conjugateOn (w:Word I) (z:G) (f:I→G) (i:I) := by classical exact if uses w i then conj z (f i) else f i

theorem applied {w:Word I} {i:I} (h:uses w i) (z:G) (f:I→G) : conjugateOn w z f i=conj z (f i) := by simp [conjugateOn,h]
theorem missed {w:Word I} {i:I} (h:¬uses w i) (z:G) (f:I→G) : conjugateOn w z f i=f i := by simp [conjugateOn,h]

theorem conjugateOn_cancel (w:Word I) (z:G) (f:I→G) : conjugateOn w z⁻¹ (conjugateOn w z f)=f := by
  classical
  funext i; by_cases h:uses w i <;> simp [conjugateOn,conj,h,mul_assoc]

noncomputable def twist (a:Lit I) (w:Word I) (ha:¬uses w a.1) : Nielsen I where
  sub := {
    toFun := fun f=>conjugateOn w (lit f a) f
    invFun := fun f=>conjugateOn w (lit f a)⁻¹ f
    left_inv := fun f=>by
      have anchor : lit (conjugateOn w (lit f a) f) a=lit f a := congrArg (signed a.2) (missed ha _ _)
      dsimp only; rw [anchor]; exact conjugateOn_cancel _ _ _
    right_inv := fun f=>by
      have anchor : lit (conjugateOn w (lit f a)⁻¹ f) a=lit f a := congrArg (signed a.2) (missed ha _ _)
      dsimp only; rw [anchor]; simpa only [inv_inv] using conjugateOn_cancel w (lit f a)⁻¹ f }
  natural k f := by
    funext i; by_cases h:uses w i
    · change conjugateOn w _ _ i=k (conjugateOn w _ _ i)
      rw [applied h,applied h]
      simp [lit,signed_map,conj]
    · exact (missed h _ _).trans (congrArg k (missed h _ _)).symm

end WellNestedWordProblem.SurfaceGraph.Polygon
