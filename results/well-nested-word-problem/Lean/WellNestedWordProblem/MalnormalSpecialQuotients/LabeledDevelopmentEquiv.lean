import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantLocalModels
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallUnitSteps

/-! Equivariant special labels retain the actual vertex
development and its labelled edges, including after
passing to the finite orbit model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V G : Type} [Group G] [MulAction G V] {E : L→L→Prop}
variable [Finite (Orbit G V)]

theorem development_of_integrated_labels
    (X : Local E V) (stable : ∀ a,Equivariant G (X.edge a)) (o : V)
    (dev : V→Artin E) (base : dev o=1)
    (step : ∀ a,∀ {x y},X.edge a x y → dev y=dev x*gen E a)
    (conn : ∀ x,∃ g : Artin E,Path X o g x) :
    let Y := quotientLocal X stable
    ∃ e : V≃sites Y (point G o),
      (∀ x,(e x).val=dev x) ∧ (∀ x,proj Y (point G o) (e x)=point G x) ∧
      ∀ a x y,X.edge a x y ↔ (e y).val=(e x).val*gen E a := by
  let Y := quotientLocal X stable
  have path (x : V) : Path X o (dev x) x := by
    obtain ⟨g,walk⟩ := conn x
    have value := path_develop X dev step walk
    rw [base,one_mul] at value
    exact value.symm ▸ walk
  let emb (x : V) : sites Y (point G o) := ⟨dev x,point G x,path_project stable (path x)⟩
  have injective : Function.Injective emb := by
    intro x y eq
    have same : dev x=dev y := congrArg Subtype.val eq
    have walk := (path x).reverse.append (path y)
    rw [same,inv_mul_cancel] at walk
    exact endpoints_of_trivial_label X walk
  have onto : Function.Surjective emb := by
    intro s
    obtain ⟨q,_,walk⟩ := path_lift stable (reaches Y (point G o) s) o rfl
    refine ⟨q,Subtype.ext ?_⟩
    change dev q=s.val
    simpa only [base,one_mul] using path_develop X dev step walk
  let e := Equiv.ofBijective emb ⟨injective,onto⟩
  refine ⟨e,fun _=>rfl,fun x=>proj_of_path Y (emb x) (path_project stable (path x)),?_⟩
  intro a x y
  change X.edge a x y ↔ dev y=dev x*gen E a
  constructor
  · exact step a
  · intro eq
    have walk := (path x).reverse.append (path y)
    rw [eq,inv_mul_cancel_left] at walk
    exact positive_edge_of_path X a walk

theorem development_of_equivariant_local_labels
    (X : Local E V) (B : Graded V) (o : V)
    (zero : B.level o=0) (root : ∀ x,B.level x=0 → x=o)
    (free : ∀ g : G,g • o=o → g=1)
    (move : ∀ g : G,∀ {x y},B.edge x y → B.edge (g • x) (g • y))
    (stable : ∀ a,Equivariant G (X.edge a))
    (weight : V→V→Artin E) (closed : Closed B weight)
    (preserve : ∀ g : G,∀ {x y},B.edge x y → weight (g • x) (g • y)=weight x y)
    (labels : ∀ {x y},B.edge x y → ∃ a,X.edge a x y ∨ X.edge a y x)
    (read : ∀ a,∀ {x y},X.edge a x y → B.edge x y ∧ weight x y=gen E a) :
    let Y := quotientLocal X stable
    ∃ (f : G≃*loops Y (point G o)) (e : V≃sites Y (point G o)),
      (∀ g x,(e (g • x)).val=(f g).val*(e x).val) ∧
      (∀ x,proj Y (point G o) (e x)=point G x) ∧
      ∀ a x y,X.edge a x y ↔ (e y).val=(e x).val*gen E a := by
  let charts : ChamberSheets B G (Artin E) := {
    edge := weight
    closed := closed
    act := fun _ _=>1
    identity := fun _=>rfl
    product := fun _ _ _=>(mul_one 1).symm
    natural := fun g {_ _} e=>by simpa only [mul_one,one_mul] using preserve g e }
  let dev := potential B weight
  have base : dev o=1 := by rw [show dev o=potential B weight o from rfl,potential,dite_eq_left zero]
  have step (a : L) {x y : V} (adj : X.edge a x y) : dev y=dev x*gen E a := by
    have eq := integrate B weight closed (read a adj).1
    rwa [(read a adj).2,eq_comm] at eq
  have connected := labeled_paths_of_graded_adjacency X B o root (fun {_ _} e=>labels e)
  obtain ⟨e,coords,projects,edges⟩ := development_of_integrated_labels X stable o dev base step connected
  obtain ⟨hom,formula⟩ := sheet_representation B o root move charts
  have natural (g : G) (x : V) : dev (g • x)=hom g*dev x := by
    have eq := formula g x
    change hom g=dev (g • x)*1*(dev x)⁻¹ at eq
    rw [eq,mul_one,inv_mul_cancel_right]
  have atRoot (g : G) : dev (g • o)=hom g := by rw [natural,base,mul_one]
  have same := loops_eq_image X stable o hom dev base step atRoot (fun h=>connected (h • o))
  have faithful : Function.Injective hom := by
    apply (injective_iff_map_eq_one hom).mpr
    intro g killed
    apply free
    apply e.injective
    apply Subtype.ext
    rw [coords,coords,atRoot,killed,base]
  let f := (MonoidHom.ofInjective faithful).trans (MulEquiv.subgroupCongr same.symm)
  exact ⟨f,e,fun g x=>by rw [coords,coords,natural]; rfl,projects,edges⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.development_of_equivariant_local_labels
