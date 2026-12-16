import WellNestedWordProblem.CubicalGeometry.LinkGerms
import WellNestedWordProblem.CubicalGeometry.StabilizerQuasiconvex
import WellNestedWordProblem.CubicalGeometry.VertexLink

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

private theorem fixed_colour {g:G} {v:Orientation seeds} (fix:translateChoice g v=v) (U:Set G):
    shifted g⁻¹ U∈v.chosen ↔ U∈v.chosen :=
  show U∈(translateChoice g v).chosen ↔ _ by rw [fix]

private theorem fixed_side {v:Vertices seeds} (d:Direction v) (g:G)
    (root:translateChoice g v.val=v.val) (next:translateChoice g d.val.val=d.val.val) :
    shifted g (side d)=side d := by
  have root':shifted g (side d)∈v.val.chosen:=(fixed_colour root _).mp (by simpa using (side_at d).1)
  have next':shifted g (side d)∉d.val.val.chosen:=fun h=>(side_at d).2 (by simpa using (fixed_colour next _).mpr h)
  have inside:shifted g (side d)∈v.val.chosen\d.val.val.chosen:=⟨root',next'⟩
  simpa [side_diff] using inside

/-- An automorphism of the wallspace fixes a cubical corner and every
one of its outgoing germs iff it fixes every vertex of its spanning
cube. The chosen cell is in the principal component. -/
theorem corner_stabilizer_cell (v:Vertices seeds) (S:Finset (Direction v))
    (clique:∀a∈S,∀b∈S,a≠b→(linkGraph v).Adj a b) :
    ∃c:Finset (Orientation seeds),Good c ∧ v.val∈c ∧ (∀d∈S,d.val.val∈c) ∧
      ∀g:G,g∈pointGroup c ↔ translateChoice g v.val=v.val ∧ ∀d∈S,translateChoice g d.val.val=d.val.val := by
  classical
  obtain ⟨c,cube,base,inside,_,all_⟩:=clique_cube_chart v S clique
  refine ⟨c,⟨cube,?_⟩,base,inside,?_⟩
  · intro y hy
    obtain ⟨J,_,rule⟩:=all_ y hy
    have finite:(v.val.chosen\y.chosen).Finite:=J.finite_toSet.subset (by
      intro U hu
      by_contra missing
      exact hu.2 ((rule U).mpr (Or.inl ⟨hu.1,missing⟩)))
    exact v.property.trans ⟨(exact_walk _ _ finite).choose⟩
  · intro g
    rw [mem_pointGroup]
    constructor
    · exact fun fix=>⟨fix _ base,fun d hd=>fix _ (inside d hd)⟩
    · rintro ⟨root,neighbours⟩ y hy
      obtain ⟨J,sub,rule⟩:=all_ y hy
      have stable (U:Set G) (hu:U∈J):shifted g U=U:=by
        obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp (sub hu)
        exact fixed_side d g root (neighbours d hd)
      have moves (U:Set G):shifted g⁻¹ U∈J ↔ U∈J := by
        constructor
        · intro mem
          have eq:=stable _ mem
          rw [shift_shift_inv] at eq
          rwa [eq]
        · intro mem
          have eq:=congrArg (shifted g⁻¹) (stable _ mem)
          rw [shift_inv_shift] at eq
          rwa [←eq]
      apply Orientation.ext_chosen (Set.ext ?_)
      intro U
      change shifted g⁻¹ U∈y.chosen ↔ U∈y.chosen
      rw [rule,rule]
      simp only [flipChoice,fixed_colour root,moves,←shifted_compl]

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.corner_stabilizer_cell
