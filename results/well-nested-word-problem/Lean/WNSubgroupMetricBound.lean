import WNGeodesicBlockSpelling
import WNGeodesicPairBound
import WNGrammarHyperbolicity

namespace WellNestedWordProblem.Classification
open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.GeodesicPairs
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G H A B:Type} [Group G] [Group H] {e:A→G} {b:B→H}

/-- Every finitely generated subgroup of a group with well-nested word
problem is undistorted. Both word metrics here are the actual metrics
of the two supplied finite symmetric markings. -/
theorem subgroup_undistorted (m:Marking e) (small:Marking b) (i:H→*G) (inj:Function.Injective i)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | read e w=1}) :
    ∃L:Nat,∀h:H,(wordDistance small).d 1 h ≤ L*((wordDistance m).d 1 (i h)+1) := by
  classical
  let mm := TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m
  have sub := subgroup_word_problem (val:=b) mm small.letters small.all i inj (map_one i) (map_mul i) wp
  obtain ⟨C,hyp⟩ := (geometric_conclusions small sub).1
  let D := 2*C+1
  obtain ⟨K,count⟩ := bounded_paths mm wp (Subtype.val:Sphere small D→H) i inj (straight small D)
    (fun h=>(wordDistance small).d 1 h) (proper_blocks small C hyp)
  let ball := (MullerSchupp.Treewidth.finiteBall small 1 D).toFinset
  let M := ball.sup (fun t=>m.norm.len (i t))
  refine ⟨D*(K*(M+1)+1),?_⟩
  intro h
  obtain ⟨u,t,good,eq,short,upper⟩ := block_spelling small D (by dsimp [D]; omega) h
  let y := (u.map Subtype.val).prod
  obtain ⟨w,word,len⟩ := m.shortest ((i y)⁻¹)
  have bound := count u w good (by
    rw [←ShortCoset.read_eval e w,word]
    exact mul_inv_cancel _)
  have ht : m.norm.len (i t) ≤ M := Finset.le_sup (f:=fun t=>m.norm.len (i t))
    (List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball small 1 t D short.le))
  have xx : y = h*t⁻¹ := by rw [←eq]; dsimp only [y]; group
  have range : w.length ≤ m.norm.len (i h)+M := by
    rw [len,show m.norm.len (i y)⁻¹=m.norm.len (i y) from m.norm.inverse _,xx,map_mul,map_inv]
    exact (m.norm.mult _ _).trans (Nat.add_le_add_left ((m.norm.inverse (i t)).le.trans ht) _)
  have size : (wordDistance m).d 1 (i h)=m.norm.len (i h) := by
    change m.norm.len ((1:G)⁻¹*i h)=_; simp
  rw [size]
  apply upper.trans
  have next : u.length+1 ≤ K*(m.norm.len (i h)+M+1)+1 := by
    exact Nat.add_le_add_right (bound.trans (Nat.mul_le_mul_left K (by omega))) 1
  calc D*(u.length+1) ≤ D*(K*(m.norm.len (i h)+M+1)+1) := Nat.mul_le_mul_left _ next
       _ ≤ D*(K*(M+1)+1)*(m.norm.len (i h)+1) := by nlinarith only [Nat.zero_le (D*K*M*m.norm.len (i h)),Nat.zero_le (D*m.norm.len (i h))]

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.subgroup_undistorted
