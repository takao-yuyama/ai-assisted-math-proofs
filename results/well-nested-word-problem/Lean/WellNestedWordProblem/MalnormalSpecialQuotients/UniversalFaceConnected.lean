import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalFaceCover

/-! Every lift of a face can be joined to every other by
comparisons in the universal face cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory
variable {C:Type} [Preorder C] {o:FreeGroupoid C}
abbrev Zig (u v:Site o) := Relation.EqvGen (fun a b:Site o=>a≤b) u v

theorem along_zig {x y:FreeGroupoid C} (p:x⟶y):
    ∀q:o⟶x,Zig (C:=C) (o:=o) (start (C:=C) (x:=x.as.as) q) (start (C:=C) (x:=y.as.as) (q≫p)):=by
  induction p using FreeGroupoid.hom_rec with
  | homMk f=>intro q; exact .rel _ _ (forward q (leOfHom f))
  | @comp x y z f g ih jh=>
    intro q
    have eq:start (C:=C) (o:=o) (x:=z.as.as) ((q≫f)≫g)=start (C:=C) (o:=o) (x:=z.as.as) (q≫(f≫g)):=congrArg _ (Category.assoc q f g)
    exact Eq.mp (congrArg (fun s:Site o=>Zig (start (C:=C) (x:=x.as.as) q) s) eq)
      (Relation.EqvGen.trans _ _ _ (ih q) (jh (q≫f)))
  | @inv x y f ih=>
    intro q
    have e:=ih (q≫inv f)
    have arrow:(q≫inv f)≫f=q:=by simp
    have eq:start (C:=C) (o:=o) (x:=y.as.as) ((q≫inv f)≫f)=start (C:=C) (o:=o) (x:=y.as.as) q:=congrArg _ arrow
    rw [←eq]; exact Relation.EqvGen.symm _ _ e

theorem zig (a b:Site o):Zig a b:=by
  obtain ⟨x,p⟩:=a
  obtain ⟨y,q⟩:=b
  have e:=along_zig (C:=C) (o:=o) (inv p≫q) p
  have arrow:p≫(inv p≫q)=q:=by simp
  have eq:start (C:=C) (o:=o) (x:=y) (p≫(inv p≫q))=start (x:=y) q:=congrArg _ arrow
  change Zig (start (C:=C) (x:=x) p) (start (C:=C) (x:=y) q)
  rw [←eq]; exact e

#print axioms zig
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

