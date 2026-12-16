import WNPrimeTorsionInfiniteEdgeReduction
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport

/-! Remove the auxiliary ambient embedding at the entrance
to the infinite edge argument. All the edge hypotheses can
be read in one intrinsic marking of the splitting group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] WNPlane.projectInstance

def IntrinsicInfiniteProperEdgeCombination : Prop :=
  ∀ {G V T : Type} [Group G] {gen : T → G},
    letI := WNPlane.projectLaw G
    ∀ (m : Marking gen) (C : ℕ),Rips.FourPoint (wordDistance m) C  →
    ∀ (X : SimpleGraph V) [MulAction G V],
      X.IsTree  →  WNPlane.TreeAction.Preserves G X  →
      WithoutInversions G X  →  Cocompact (A:=G) X  →
      ∀ {u v : V},X.Adj u v  →
        (∀ x y,X.Adj x y  →  Cross G u v x y)  →
        Infinite (edgeGroup G u v)  →
        edgeGroup G u v ≠ MulAction.stabilizer G u  →
        edgeGroup G u v ≠ MulAction.stabilizer G v  →
        (∀ x y,X.Adj x y  →
          (∃ R,SetConvex (wordDistance m) (edgeGroup G x y : Set G) R) ∧
          ∀ g : G,Infinite (edgeGroup G x y⊓(edgeGroup G x y).map (MulAut.conj g).toMonoidHom : Subgroup G)  →
            g∈edgeGroup G x y)  →
        (∀ v : V,VirtualFiniteSpecialModel (MulAction.stabilizer G v))  →
        VirtualFiniteSpecialModel G

theorem infinite_proper_edge_combination_of_intrinsic_geometry (inner : IntrinsicInfiniteProperEdgeCombination) :
    InfiniteProperEdgeCombination := by
  intro A G V T ambient group gen m C hyper f inj qc X action tree moves safe compact u v
    edge single infinite trueLeft trueRight edges special
  let law := @WNPlane.projectLaw A ambient
  let _ := law
  let f' : @MonoidHom G A (@MulOneClass.toMulOne G group.toMulOneClass)
      (@MulOneClass.toMulOne A (@Electric.Combing.toGroup A law).toMulOneClass) :=
    { toFun := f
      map_one' := f.map_one
      map_mul' := f.map_mul }
  obtain ⟨R,hR⟩ := qc
  obtain ⟨B,k,n,D,intrinsic,transfer⟩ :=
    @marked_geometry_of_quasiconvex_embedding A G T law group gen m C hyper f' inj R hR
  have internal (x y : V) (e : X.Adj x y) :
      (∃ P,SetConvex (wordDistance n) (edgeGroup G x y : Set G) P) ∧
      ∀ g : G,Infinite (edgeGroup G x y⊓(edgeGroup G x y).map (MulAut.conj g).toMonoidHom : Subgroup G)  →
        g∈edgeGroup G x y :=
    ⟨(transfer (edgeGroup G x y : Set G)).mpr (edges x y e).1,(edges x y e).2⟩
  exact inner n D intrinsic X tree moves safe compact edge single infinite trueLeft trueRight internal special

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.infinite_proper_edge_combination_of_intrinsic_geometry
