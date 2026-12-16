import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWalls

/-! A signed local map transports geometric wall labels. Reversing
the orientation of a label reverses both opposite sides together. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V M U : Type} {E : L→L→Prop} {F : M→M→Prop}
variable (X : Local E V) (Y : Local F U)
variable (f : V→U) (label : L→M) (positive : L→Bool)
variable (maps : ∀ a {x y},X.edge a x y → step Y (positive a) (label a) (f x) (f y))
variable (commutes : ∀ a b,(E a b ∨ E b a) → F (label a) (label b) ∨ F (label b) (label a))

def transportedHyperplane : Hyperplane X→Hyperplane Y :=
  Quot.lift (fun e=>crossed Y (positive e.val.1) (label e.val.1) (f e.val.2.1) (f e.val.2.2)
    (maps e.val.1 e.property)) (by
      rintro ⟨⟨a,x,y⟩,e⟩ ⟨⟨a',u,v⟩,e'⟩ ⟨eq,b,h,forward|backward⟩
      all_goals change a=a' at eq; subst a'
      · exact parallel Y (positive a) (positive b) (label a) (label b) (commutes a b h)
          (maps a e) (maps b forward.1) (maps b forward.2) (maps a e')
      · exact (parallel Y (positive a) (positive b) (label a) (label b) (commutes a b h)
          (maps a e') (maps b backward.1) (maps b backward.2) (maps a e)).symm)

theorem transported_hyperplane_on_edge (a : L) {x y : V} (e : X.edge a x y) :
    transportedHyperplane X Y f label positive maps commutes (wall X a e)=
      crossed Y (positive a) (label a) (f x) (f y) (maps a e) :=
  rfl

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.transported_hyperplane_on_edge
