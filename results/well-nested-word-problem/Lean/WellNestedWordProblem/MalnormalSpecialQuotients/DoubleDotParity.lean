import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCover
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels

/-! Mod-two intersection with every hyperplane is a homomorphism
on the actual based loop group. Its normal finite-index kernel is
the based group of the finite cubical parity cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type} [Finite L] [Finite V] {E:L→L→Prop} (X:Local E V) (o:V)

private theorem unique {p q r:Sheets X} {g:Artin E} (a:Path (cover X) p g q) (b:Path (cover X) p g r) : q=r :=
  (actionHom (cover X) g).injective ((path_action (cover X) a).trans (path_action (cover X) b).symm)

noncomputable def displacement (g:loops X o) : Mask X := (lift X g.property 0).choose

theorem reached (g:loops X o) : Path (cover X) (o,0) g.val (o,displacement X o g) := (lift X g.property 0).choose_spec

theorem shifted_loop (g:loops X o) (r:Mask X) : Path (cover X) (o,r) g.val (o,displacement X o g+r) := by
  simpa only [shift,zero_add] using translated X (reached X o g) r

noncomputable def parity : loops X o→*Multiplicative (Mask X) where
  toFun g:=Multiplicative.ofAdd (displacement X o g)
  map_one':=by
    have e:=unique X (reached X o 1) (Path.nil (o,0))
    exact congrArg Prod.snd e
  map_mul' g h:=by
    have p:Path (cover X) (o,0) (g*h).val (o,displacement X o h+displacement X o g):=
      (reached X o g).append (shifted_loop X o h (displacement X o g))
    have eq:=congrArg Prod.snd (unique X (reached X o (g*h)) p)
    change displacement X o (g*h)=displacement X o g+displacement X o h
    exact eq.trans (add_comm ..)

theorem kernel_path (g:loops X o) : g∈(parity X o).ker ↔ Path (cover X) (o,0) g.val (o,0) := by
  change displacement X o g=0 ↔ _
  constructor
  · intro e; exact e ▸ reached X o g
  · intro p; exact congrArg Prod.snd (unique X (reached X o g) p)

theorem kernel_image : (parity X o).ker.map (loops X o).subtype=loops (cover X) (o,0) := by
  ext g
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact (kernel_path X o h).mp hh
  · intro p
    refine ⟨⟨g,forget X p⟩,?_,rfl⟩
    exact (kernel_path X o _).mpr p

theorem finite_normal_cover (sy:∀a b,E a b→E b a) (irr:∀a,¬E a a) :
    (parity X o).ker.FiniteIndex ∧ (parity X o).ker.Normal ∧ FiniteSpecialModel (parity X o).ker := by
  let K:=(parity X o).ker
  let e:=K.equivMapOfInjective (loops X o).subtype Subtype.val_injective
  exact ⟨inferInstance,inferInstance,L,Sheets X,inferInstance,inferInstance,E,sy,irr,cover X,(o,0),
    ⟨e.trans (MulEquiv.subgroupCongr (kernel_image X o))⟩⟩

#print axioms finite_normal_cover
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

