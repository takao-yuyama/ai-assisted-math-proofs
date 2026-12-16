import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticResolution
import WellNestedWordProblem.RelativeSurfaceMaps.CoverRank
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {G H I J X:Type} [Group G] [Group H]
noncomputable def QuadraticFamily.defect {a:I→G} (P:QuadraticFamily a):ℤ:=
  ∑v,((Nat.card (P.piece v).X:ℤ)-1)

theorem QuadraticFamily.post_defect [Fintype I] {a:I→G} {b:J→H} (P:QuadraticFamily a) (F:Hom b a)
    (n:ℕ) (pos:0<n) (weight:∀j,WellNestedWordProblem.SurfaceGraph.Seam.total F.port F.degree j=n):
    (P.post F n pos weight).defect=P.defect:=rfl

variable [Fintype I] [Fintype J] [Fintype X]
variable (w:I→Word X) (once:Function.Bijective (letterAt w)) {a:J→H}
theorem Parallel.quadratic_defect (P:Parallel (fun i=>value FreeGroup.of (w i)) a):
    (P.resolveQuadratic w once).defect=2*((Nat.card X:ℤ)-1):=by
  classical
  let _ :Fintype (Rest P.project P.onto):=Fintype.ofFinite _
  have split:(@Finset.univ _ (partsFinite P.project P.onto))=Finset.univ.disjSum Finset.univ:=by ext v;cases v <;>simp
  change (∑v:Parts P.project P.onto,((Nat.card ((P.charts w once v).X):ℤ)-1))=_
  rw [split,Finset.sum_disjSum]
  have left (b:Bool):Nat.card ((P.charts w once (.inl b)).X)=Nat.card X:=rfl
  have right (x:Rest P.project P.onto):Nat.card ((P.charts w once (.inr x)).X)=1:=by
    change Nat.card Annulus.A=1
    simp [Annulus.A,WellNestedWordProblem.SurfaceGraph.Name]
  simp only [left,right]
  simp [two_mul];ring
#print axioms Parallel.quadratic_defect
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
