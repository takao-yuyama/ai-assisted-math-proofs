import WellNestedWordProblem.MalnormalSpecialQuotients.CoreLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopment
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteSpecialModels
import WellNestedWordProblem.CubicalGeometry.ChamberMonodromy

/-! Equivariant local Salvetti labels integrate to Artin coordinates
on the graded cover. With a free action at the base vertex and
finitely many vertex orbits this gives a finite special model of the
acting group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.SquarePaths
noncomputable section

variable {V L G : Type} [Group G] [MulAction G V] {E : L→L→Prop}

theorem endpoints_of_trivial_label (X : Local E V) {x y : V} (p : Path X x 1 y) : x=y := by
  obtain ⟨w,value,read⟩ := Development.spell X p
  have minimum : Minimal E [] := fun _ _ => Nat.zero_le _
  have nil : Reads X x [] y := any_shortest X read minimum (value.symm)
  cases nil
  rfl

theorem labeled_paths_of_graded_adjacency (X : Local E V) (B : Graded V) (o : V)
    (root : ∀ x,B.level x=0 → x=o)
    (labels : ∀ {x y},B.edge x y → ∃ a,X.edge a x y ∨ X.edge a y x) (v : V) :
    ∃ g : Artin E,Path X o g v := by
  induction level : B.level v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases isRoot : B.level v=0
    · rw [root v isRoot]
      exact ⟨1,.nil o⟩
    · obtain ⟨u,edge,lower⟩ := B.down v isRoot
      obtain ⟨g,path⟩ := ih (B.level u) (by omega) u rfl
      obtain ⟨a,forward|backward⟩ := labels edge
      · exact ⟨_,path.plus a forward⟩
      · exact ⟨_,path.minus a backward⟩

theorem finite_special_model_of_equivariant_local_labels [Finite L] [Finite (Orbit G V)]
    (X : Local E V) (B : Graded V) (o : V)
    (zero : B.level o=0) (root : ∀ x,B.level x=0 → x=o)
    (free : ∀ g : G,g • o=o → g=1) (symm : ∀ a b,E a b → E b a) (irr : ∀ a,¬E a a)
    (moves : ∀ g : G,∀ {x y},B.edge x y → B.edge (g • x) (g • y))
    (stable : ∀ a,Equivariant G (X.edge a))
    (weight : V→V→Artin E) (closed : Closed B weight)
    (preserve : ∀ g : G,∀ {x y},B.edge x y → weight (g • x) (g • y)=weight x y)
    (labels : ∀ {x y},B.edge x y → ∃ a,X.edge a x y ∨ X.edge a y x)
    (read : ∀ a,∀ {x y},X.edge a x y → B.edge x y ∧ weight x y=gen E a) :
    FiniteSpecialModel G := by
  let charts : ChamberSheets B G (Artin E) := {
    edge := weight
    closed := closed
    act := fun _ _ => 1
    identity := fun _ => rfl
    product := fun _ _ _ => (mul_one 1).symm
    natural := fun g {_ _} e => by simpa only [mul_one,one_mul] using preserve g e }
  obtain ⟨f,formula⟩ := sheet_representation B o root moves charts
  let coords := potential B weight
  have base : coords o=1 := by rw [show coords o=potential B weight o from rfl,potential,dite_eq_left zero]
  have orbit (g : G) : coords (g • o)=f g := by
    have eq := formula g o
    change f g=coords (g • o)*1*(coords o)⁻¹ at eq
    simpa only [base,mul_one,inv_one] using eq.symm
  have step (a : L) {x y : V} (e : X.edge a x y) : coords y=coords x*gen E a := by
    have eq := integrate B weight closed (read a e).1
    rwa [(read a e).2,eq_comm] at eq
  have connected (g : G) : ∃ z,Path X o z (g • o) := labeled_paths_of_graded_adjacency X B o root labels _
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro g hg
    obtain ⟨a,p⟩ := connected g
    have same : f g=a := by
      simpa only [orbit,base,one_mul] using path_develop X coords step p
    have path : Path X o 1 (g • o) := ((same.symm.trans hg) ▸ p)
    exact free g (endpoints_of_trivial_label X path).symm
  let Y := quotientLocal X stable
  let anchor := point G o
  have loops_eq : loops Y anchor=f.range := loops_eq_image X stable o f coords base step orbit connected
  let e := MonoidHom.ofInjective inj
  exact ⟨L,Orbit G V,inferInstance,inferInstance,E,symm,irr,Y,anchor,
    ⟨e.trans (MulEquiv.subgroupCongr loops_eq.symm)⟩⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.finite_special_model_of_equivariant_local_labels
