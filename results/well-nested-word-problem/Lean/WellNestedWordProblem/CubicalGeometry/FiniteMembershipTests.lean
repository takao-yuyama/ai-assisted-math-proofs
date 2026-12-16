import WellNestedWordProblem.CubicalGeometry.PatternProducts
import WellNestedWordProblem.CubicalGeometry.ExactPatternComposition
import WellNestedWordProblem.CubicalGeometry.AllHeightEmbeddedCells

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open scoped Pointwise
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {I G A:Type} [GroupLaw G] [Group A]

theorem detects_constant (H:I→Subgroup G) (π:G→*A) (g:G) (test:ExactPattern H [Sum.inl g] π):π g=1 → g=1:=by
  intro killed
  have val:Values H [.inl g] π:=⟨[.inl g],rfl,by simpa [factorValue] using killed⟩
  have actual:=test.feasible val
  change Values H [.inl g] (MonoidHom.id G) at actual
  symm
  simpa [values_iff_product,patternSet] using actual

theorem membership_values (H:I→Subgroup G) (π:G→*A) (i:I) (g:G):
    Values H [.inl g⁻¹,.inr i] π ↔ π g∈(H i).map π:=by
  rw [values_iff_product]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,patternSet,map_inv]
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    have eq:a=(π g)⁻¹:=ha
    have same:b=π g:=by rw [eq] at e; exact inv_mul_eq_one.mp e |>.symm
    exact same ▸ hb
  · intro mem
    exact ⟨_,rfl,_,mem,inv_mul_cancel _⟩

theorem detects_membership (H:I→Subgroup G) (π:G→*A) (i:I) (g:G)
    (test:ExactPattern H [.inl g⁻¹,.inr i] π):π g∈(H i).map π → g∈H i:=by
  intro mem
  have actual:=test.feasible ((membership_values H π i g).mpr mem)
  change Values H [.inl g⁻¹,.inr i] (MonoidHom.id G) at actual
  simpa using (membership_values H (MonoidHom.id G) i g).mp actual
end WellNestedWordProblem.CubicalGeometry.Depth

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.Depth Classical
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

theorem embedding_tests (L:LocalFamily seeds):
    ∃tests:Finset (Pattern G L.cells),∀{A:Type} [Group A] (π:G→*A),
      (∀w∈tests,ExactPattern (fun i:L.cells=>pointGroup i.val) w π) → CellsEmbedded seeds π.ker:=by
  classical
  let J:=(i:L.cells)×(i.val×i.val)
  have witnesses (j:J):=corner_test L j.2.1.val j.2.2.val ((L.good j.1.val j.1.property).2 _ j.2.1.property)
  choose sub elt good using witnesses
  let test (j:J):Pattern G L.cells:=[.inl (elt j)⁻¹,.inr (sub j)]
  refine ⟨Finset.univ.image test,?_⟩
  intro A _ π safe c hc a ha b hb n hn moves
  obtain ⟨t,mem⟩:=L.cover c hc
  let i:L.cells:=⟨_,mem⟩
  let x:i.val:=⟨translateChoice t a,Finset.mem_image_of_mem _ ha⟩
  let y:i.val:=⟨translateChoice t b,Finset.mem_image_of_mem _ hb⟩
  let j:J:=⟨i,x,y⟩
  have eq:x.val=y.val:=good j π (detects_membership _ π (sub j) (elt j) (safe _ (Finset.mem_image_of_mem test (Finset.mem_univ j))))
    (MulAut.conj t n) (Subgroup.Normal.conj_mem inferInstance _ hn t)
    (by change translateChoice (MulAut.conj t n) (translateChoice t a)=translateChoice t b
        rw [←moves]; simp [MulAut.conj_apply,translateChoice_mul,mul_assoc])
  simpa [x,y,translateChoice_mul] using congrArg (translateChoice t⁻¹) eq

#print axioms embedding_tests
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
