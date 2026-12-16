import WellNestedWordProblem.CubicalGeometry.ExactPatternComposition
import WellNestedWordProblem.CubicalGeometry.FillingPatternTests
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] [Fintype I] {ev:T→G}

noncomputable def boundedWords {X:Type} (s:Finset X):Nat→Finset (List X) := by
  classical
  exact fun n=>Nat.rec {[]} (fun _ prev=>insert [] ((s×ˢprev).image (fun p=>p.1::p.2))) n

theorem boundedWords_mem {X:Type} (s:Finset X) (w:List X) (n:Nat) (short:w.length≤n) (letters:∀x∈w,x∈s):
    w∈boundedWords s n:=by
  classical
  induction n generalizing w with
  | zero=>obtain rfl : w=[]:=List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero short); simp [boundedWords]
  | succ n ih=>
    cases w with
    | nil=>simp [boundedWords]
    | cons x t=>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(x,t),Finset.mem_product.mpr ⟨letters x (by simp),
        ih t (by simpa using short) (fun y hy=>letters y (by simp [hy]))⟩,rfl⟩

noncomputable def alphabet (m:Marking ev) (I:Type) [Fintype I] (B:Nat):Finset (G⊕I):=by
  classical
  let S:Finset G:=(MullerSchupp.Treewidth.finiteBall m 1 B).toFinset
  exact (S.image Sum.inl) ∪ (Finset.univ.image Sum.inr)

theorem catalog_contains (m:Marking ev) (H:I→Subgroup G) (s:List (Factor H)) {B L:Nat}
    (len:s.length≤L) (cost:(s.map (factorCost m)).sum≤B):
    s.map Factor.tag∈boundedWords (alphabet m I B) L:=by
  classical
  apply boundedWords_mem _ _ _ (by simpa using len)
  rintro y hy
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hy
  rcases a with g|⟨i,h⟩
  · apply Finset.mem_union_left
    apply Finset.mem_image_of_mem
    apply List.mem_toFinset.mpr
    apply MullerSchupp.Treewidth.contains_ball
    have small : factorCost m (H:=H) (.inl g)≤(s.map (factorCost m)).sum:=List.le_sum_of_mem (List.mem_map.mpr ⟨_,ha,rfl⟩)
    change MullerSchupp.CenterGeometry.dist m.norm 1 g≤B
    have dist' : MullerSchupp.CenterGeometry.dist m.norm 1 ((1:G)*g)=m.norm.len g:=MullerSchupp.CenterGeometry.dist_offset m.norm 1 g
    have dist:MullerSchupp.CenterGeometry.dist m.norm 1 g=m.norm.len g:=by simpa only [one_mul] using dist'
    exact dist.le.trans (small.trans cost)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.catalog_contains
