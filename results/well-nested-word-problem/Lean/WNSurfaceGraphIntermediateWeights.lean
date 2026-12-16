import WNSurfaceGraphIntermediateAtlas
import WNSurfaceGraphQuadraticWeights
namespace WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {I E G C T:Type} [Fintype I] [Fintype E] [Fintype C] [Group G] {w:Multiword I E} {ev:T→G}
variable (M:Realization w) (o:OrientedLinks (foldedDiagram M)) (φ:FreeGroup E→*G)
variable (baseCircle:I→C) (basePower:I→ℕ) (marker:C→G)
variable (att:∀j,Ratio.Same (φ (value FreeGroup.of (w j))) ((marker (baseCircle j))^(basePower j)))

noncomputable def targets {p:FoldedPieces M o} (j:FoldedRims M o p) := baseCircle (facePort M j.val).1
noncomputable def exponents {p:FoldedPieces M o} (j:FoldedRims M o p) := basePower (facePort M j.val).1*multiplicity M j.val
noncomputable def labeled (p:FoldedPieces M o) (a:FoldedBasis M o p) := φ ((intoRose M o p) (FreeGroup.of a))

include att in
theorem attaches_to_circle {p:FoldedPieces M o} (j:FoldedRims M o p) :
    Ratio.Same (value (labeled M o φ p) (rimWord M o p j)) ((marker (targets M o baseCircle j))^(exponents M o basePower j)) := by
  let a:=(facePort M j.val).1
  let n:=multiplicity M j.val
  obtain ⟨s,h⟩:=projected_rim M o p j
  have valueEq:value (labeled M o φ p) (rimWord M o p j)=φ (intoRose M o p (value FreeGroup.of (rimWord M o p j))) := by
    rw [←val_map,←val_map]; rfl
  rw [valueEq]
  have cmp:Ratio.Same (φ (intoRose M o p (value FreeGroup.of (rimWord M o p j)))) ((φ (value FreeGroup.of (w a)))^n) := by
    rw [h,map_mul,map_mul,map_inv,map_pow]
    cases sign:(facePort M j.val).2 with
    | true=>exact Or.inl (isConj_iff.mpr ⟨φ s,rfl⟩).symm
    | false=>
      apply Or.inr; apply IsConj.symm
      apply isConj_iff.mpr; refine ⟨φ s,?_⟩
      simp [signed,a,n,map_inv]
  have scaled:Ratio.Match (φ (value FreeGroup.of (w a))) (1*n) (marker (baseCircle a)) (basePower a*n):=
    Ratio.scale (show Ratio.Match _ 1 _ _ by simpa [Ratio.Match] using att a) n
  exact cmp.trans (by simpa only [Ratio.Match,one_mul,targets,exponents,a,n] using scaled)

include att in
theorem synchronized_covers (m:Marking ev) (wp:IsWellNestedMCFL {z | read ev z=1})
    (inf:∀c,MullerSchupp.ParentCosets.InfiniteOrder (marker c)) (pos:∀j,0<basePower j) :
    ∃K:C→ℕ,(∀c,0<K c) ∧
      (∀(p:FoldedPieces M o) (j:FoldedRims M o p),exponents M o basePower j∣K (targets M o baseCircle j) ∧
        3≤K (targets M o baseCircle j)/exponents M o basePower j) ∧
      ∀p,∃(N:Subgroup (FreeGroup (FoldedBasis M o p))) (_:N.Normal) (_:N.FiniteIndex),
        ∀(j:FoldedRims M o p) (s:FreeGroup (FoldedBasis M o p)) (k:ℕ),s*(value FreeGroup.of (rimWord M o p j))^k*s⁻¹∈N ↔
          K (targets M o baseCircle j)/exponents M o basePower j∣k := by
  classical
  let _:=Fintype.ofFinite (FoldedPieces M o)
  let _ (p:FoldedPieces M o):=Fintype.ofFinite (FoldedRims M o p)
  obtain ⟨K,h,d,e⟩:=Degree.weighted_charts m wp marker inf (FoldedBasis M o) (FoldedRims M o) (rimWord M o)
    (rim_census M o) (labeled M o φ) (fun j=>targets M o baseCircle j.2) (fun j=>exponents M o basePower j.2)
    (fun j=>Nat.mul_pos (pos _) (degree_spec M j.2.val).1)
    (fun j=>attaches_to_circle M o φ baseCircle basePower marker att j.2)
  exact ⟨K,h,fun p j=>d ⟨p,j⟩,e⟩

#print axioms synchronized_covers
end WellNestedWordProblem.GraphPair.Whitehead.Maximum
