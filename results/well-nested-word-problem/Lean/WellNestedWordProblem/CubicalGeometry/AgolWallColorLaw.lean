import WellNestedWordProblem.CubicalGeometry.WallOrbitColorLaw
import WellNestedWordProblem.CubicalGeometry.NearbyWallTests
import WellNestedWordProblem.CubicalGeometry.WallCoverQuotient
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexModels
import WellNestedWordProblem.CubicalGeometry.SpecialFillingModels

/-! The coorientation and proximity conclusions of Agol's wall quotient
lemma, combined with the invariant proper-colouring law on the resulting
wall orbits. The ambient group need not be residually finite. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (Orbit vertex)
open MeasureTheory
attribute [local instance] Electric.Combing.toGroup
variable {G T I W:Type} [GroupLaw G] [Fintype I] {ev:T→G} [MulAction G W] [Countable W]

theorem family_quotient_coloring {P:GroupProperty} (cls:LocalFillingClass P) (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p:I→W) (cover:∀x:W,∃(i:I)(g:G),g•x=p i) (E:SimpleGraph W) (F:Finset (W×W))
    (edges:∀x y,E.Adj x y→∃g:G,(g•x,g•y)∈F) (move:∀g:G,∀{x y},E.Adj x y→E.Adj (g•x) (g•y))
    (qc:∀i,∃Q,IsQuasiconvex m (MulAction.stabilizer G (p i)) Q)
    (U:(i:I)→Subgroup (MulAction.stabilizer G (p i))) [∀i,(U i).FiniteIndex]
    (good:∀j,P (expandedFamily (fun i=>MulAction.stabilizer G (p i)) U j) (expandedFamily (fun i=>MulAction.stabilizer G (p i)) U j).toGroup) (s:Finset G):
    ∃(A:Type) (gr:GroupLaw A),letI:=gr
    ∃(π:G→*A) (sur:Function.Surjective π),letI:=OrbitActions.induced (X:=W) π sur
      (∃(B:Type) (e:B→A) (v:Marking e) (δ:Nat),Rips.FourPoint (wordDistance v) δ) ∧
      (∀i,Finite ((MulAction.stabilizer G (p i)).map π)) ∧
      (∀i,π.ker.comap (MulAction.stabilizer G (p i)).subtype≤U i) ∧
      Set.InjOn π (s:Set G) ∧ (∀x∈π.ker,IsOfFinOrder x→x=1) ∧
      ∃k:ℕ,∃μ:ProbabilityMeasure (Orbit π.ker W→Fin (k+1)),
        (∀q:A,μ.map (InvariantGraphColoring.permute (MulAction.toPerm q))=μ) ∧
        ∀ᵐ c ∂μ.toMeasure,∀x y,E.Adj x y → c (vertex π.ker x)≠c (vertex π.ker y):=by
  classical
  let H (i:I):=MulAction.stabilizer G (p i)
  obtain ⟨near,sep⟩:=OrbitActions.nearby_wall_tests p cover E F edges
  obtain ⟨A,gr,data_⟩:=wall_cover_quotient cls m C hyp H qc U good s near
  let _:=gr
  obtain ⟨π,sur,hyper,small,orient,tests,inj,nt⟩:=data_
  refine ⟨A,gr,π,sur,hyper,small,orient,inj,nt,?_⟩
  apply orbit_coloring E (Finset.univ.image p) F π sur move _ edges _ (sep π sur (fun z hz=>(tests z hz).mp))
  · intro x
    obtain ⟨i,g,same⟩:=cover x
    exact ⟨g,same ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact small i

theorem wall_quotient_coloring (fill:SpecialModelFilling) (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (p:I→W) (cover:∀x:W,∃(i:I)(g:G),g•x=p i) (E:SimpleGraph W) (F:Finset (W×W))
    (edges:∀x y,E.Adj x y→∃g:G,(g•x,g•y)∈F) (move:∀g:G,∀{x y},E.Adj x y→E.Adj (g•x) (g•y))
    (qc:∀i,∃Q,IsQuasiconvex m (MulAction.stabilizer G (p i)) Q)
    (special:∀i,VirtualFiniteSpecialModel (MulAction.stabilizer G (p i)))
    (U:(i:I)→Subgroup (MulAction.stabilizer G (p i))) [∀i,(U i).FiniteIndex] (s:Finset G):
    ∃(A:Type) (gr:GroupLaw A),letI:=gr
    ∃(π:G→*A) (sur:Function.Surjective π),letI:=OrbitActions.induced (X:=W) π sur
      (∃(B:Type) (e:B→A) (v:Marking e) (δ:Nat),Rips.FourPoint (wordDistance v) δ) ∧
      (∀i,Finite ((MulAction.stabilizer G (p i)).map π)) ∧
      (∀i,π.ker.comap (MulAction.stabilizer G (p i)).subtype≤U i) ∧
      Set.InjOn π (s:Set G) ∧ (∀x∈π.ker,IsOfFinOrder x→x=1) ∧
      ∃k:ℕ,∃μ:ProbabilityMeasure (Orbit π.ker W→Fin (k+1)),
        (∀q:A,μ.map (InvariantGraphColoring.permute (MulAction.toPerm q))=μ) ∧
        ∀ᵐ c ∂μ.toMeasure,∀x y,E.Adj x y → c (vertex π.ker x)≠c (vertex π.ker y):=by
  classical
  let H (i:I):=MulAction.stabilizer G (p i)
  have models:∀j,specialClass (expandedFamily H U j) (expandedFamily H U j).toGroup:=by
    rintro (i|i)
    · exact special i
    · let f:=(U i).equivMapOfInjective (H i).subtype Subtype.val_injective
      exact model_transport f (virtual_model_subgroup (special i) (U i))
  exact family_quotient_coloring (special_filling_class fill) m C hyp p cover E F edges move qc U models s

#print axioms wall_quotient_coloring
end WellNestedWordProblem.CubicalGeometry.WallColoring
