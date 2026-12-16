import WNPlaneTrackedFactors
import WNPlaneElectricTests

/-! All red types and all baseline choices are handled jointly. The
finite pool and the genuine electric metric precede the blue words.
Shared factors in any resulting reference circuit yield uniformly
short distances between the corresponding actual partial products. -/
namespace WNPlane.OrientedCosets
open WellNestedWordProblem.Geometry EvaluationProduct VirtualCentralizer WellNestedWordProblem.EndpointCover
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I T Ω R X:Type} [Group F] [Group G]

def Screened (A:Axes.System G) (pool:Finset (Test (Line A) G)) (rows:R→X→G) (Q:Set X) := ∀i j:R,
  (∃t:Test (Line A) G,∀y∈Q,t.holds Subtype.val ((rows i y)⁻¹*rows j y)) →
  ∃t∈pool,∀y∈Q,t.holds Subtype.val ((rows i y)⁻¹*rows j y)

theorem red_screens [Finite Ω] {Vals Rows:Ω→Type} [∀o,Finite (Rows o)]
    (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (vc:VCCommensurators G) (A:Axes.System G) (rows:(o:Ω)→Rows o→Vals o→G) (red:(o:Ω)→Set (Vals o)) :
    ∃pool:Finset (Test (Line A) G),∃pieces:(o:Ω)→List (Set (Vals o)),
      (∀o x,x∈red o ↔ ∃Q∈pieces o,x∈Q) ∧
      ∀o Q,Q∈pieces o→Q.Nonempty ∧ Generic (fun l:Line A => l.val)
        (fun p:Rows o×Rows o => fun x => (rows o p.1 x)⁻¹*rows o p.2 x) Q ∧ Screened A pool (rows o) Q := by
  classical
  let _ (o:Ω) := Fintype.ofFinite (Rows o)
  let obs (o:Ω) (ij:Rows o×Rows o) (x:Vals o) := (rows o ij.1 x)⁻¹*rows o ij.2 x
  choose pieces good cover using fun o:Ω => generic_cover tf m wp vc A (obs o) (red o)
  let Piece (o:Ω) := {Q:Set (Vals o) // Q∈pieces o}
  let _ (o:Ω) : Finite (Piece o) := (pieces o).finite_toSet.to_subtype
  let Index := (o:Ω) × (Piece o × (Rows o×Rows o))
  let Q (i:Index) := i.2.1.val
  let ob (i:Index) := obs i.1 i.2.2
  obtain ⟨pool,all⟩ := select_pool (Val:=fun i:Index => Vals i.1) (fun l:Line A => l.val) Q ob
  refine ⟨pool,pieces,cover,?_⟩
  intro o Z hz
  obtain ⟨non,generic⟩ := good o Z hz
  exact ⟨non,generic,fun i j => all ⟨o,⟨Z,hz⟩,i,j⟩⟩

theorem shared_distance (A:Axes.System G) (f:I→F→*G) (rows:R→X→G) (Q:Set X)
    (w:R→List (Letter F (Moving f) A.Dir)) (x y:X) (tr:Tracked A f rows Q w x) (hy:y∈Q)
    (pool:Finset (Test (Line A) G)) (screen:Screened A pool rows Q) (D:Distance G)
    (left:∀c a b:G,D.d (c*a) (c*b)=D.d a b) (K:ℕ) (size:∀t∈pool,∀g:G,t.holds Subtype.val g→D.d 1 g≤K)
    (s t:R→Formal A f) (path:∀i,s i*WellNestedWordProblem.EndpointFreeProduct.spelling (shifted A f rows w x i)=t i) :
    ∀v i j b,WellNestedWordProblem.EndpointArcs.Touch s t WellNestedWordProblem.EndpointFreeProduct.direction v i b→
      WellNestedWordProblem.EndpointArcs.Touch s t WellNestedWordProblem.EndpointFreeProduct.direction v j b→D.d (rows i y) (rows j y)≤K := by
  intro v i j b hi hj
  obtain ⟨k,mem,mem'⟩ := WellNestedWordProblem.EndpointFreeProduct.shared_factors s t _ path v hi hj
  obtain ⟨test,hpool,every⟩ := screen i j (tr.shared i j k mem mem').2
  have small := size _ hpool _ (every y hy)
  have eq : D.d 1 ((rows i y)⁻¹*rows j y)=D.d (rows i y) (rows j y) := by
    simpa using (left (rows i y) 1 ((rows i y)⁻¹*rows j y)).symm
  exact eq ▸ small

#print axioms red_screens
#print axioms shared_distance
end WNPlane.OrientedCosets
