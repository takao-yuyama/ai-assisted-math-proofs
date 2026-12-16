import WellNestedWordProblem.RelativeSurfaceMaps.GeometricExistence
import WellNestedWordProblem.RelativeSurfaceMaps.ChangePowers
import WellNestedWordProblem.RelativeSurfaceMaps.SignedPeripheralMaps
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
open WellNestedWordProblem.RelativeSurfaceMaps.Relative WellNestedWordProblem.RelativeSurfaceMaps.Rotation WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam
attribute [local instance] WNPlane.projectInstance
variable {I P C J H U:Type} {X Y:I→Type} [Group H] {t:Rooted U} {a:Action H U t} (A:Pieces a X Y P C)
variable [Fintype I] [Fintype P] [Fintype C] [Fintype J] [∀i,Fintype (X i)] [∀i,Fintype (Y i)] [∀i,Nonempty (Y i)]

/-- A positive power or a conjugate of each marked cyclic generator
may occur repeatedly in the original peripheral list. The family is
essential with respect to that actual list. -/
theorem geometric_multiword {E:Type} [Fintype E] [DecidableEq E] (basis:H≃*FreeGroup E) (marked:C→Prop)
    (onto:Function.Surjective A.circle) (many:∀c,¬marked c→Nontrivial (Fiber (whereAt A.circle A.index) c))
    (n:ℕ) (pos:0<n) (mass:∀p,total A.port A.deg p=n)
    (p:J→Mark marked) (d:J→ℕ) (covers:Function.Surjective p) (positive:∀j,0<d j)
    (labels:J→H) (s:J→Bool) (b:J→H) (conj:∀j,A.root (p j).val^d j=b j*signed (s j) (labels j)*(b j)⁻¹):
    ∃F:QuadraticFamily labels,∃c:ℕ,0<c ∧ F.sheets=c*n ∧ F.defect=(c:ℤ)*(∑i,((Nat.card (X i):ℤ)-1)):=by
  obtain ⟨Q,k,kpos,sheets,rank⟩:=geometric_family A basis marked onto many n pos mass
  have live (c:Mark marked):Function.Injective (fun z:ℤ=>A.root c.val^z):=injective_zpow_iff_not_isOfFinOrder.mpr (A.unbounded _)
  obtain ⟨P,m,mpos,ps,pd⟩:=Q.change_powers p d live covers positive
  let src:=Cover.powered (fun c:Mark marked=>A.root c.val) p d
  let f:=Hom.signedLabels src labels (MonoidHom.id _) Function.injective_id s b conj
  have one (j:J):total f.port f.degree j=1:=id_degree j
  let F:=P.post f 1 (by decide) one
  refine ⟨F,m*k,Nat.mul_pos mpos kpos,?_,?_⟩
  · change 1*P.sheets=_; rw [one_mul,ps,sheets,Nat.mul_assoc]
  · change P.defect=_;rw [pd,rank];push_cast;ring
#print axioms geometric_multiword
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas
