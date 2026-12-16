import WellNestedWordProblem.RelativeSurfaceMaps.DegreeComposition
import WNBassEssentialSurfaceSubgroup
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam

variable {H I:Type} [Group H]
structure QuadraticChart (a:I→H) (J:Type) where
  X:Type
  [basisFinite:Fintype X]
  word:J→Word X
  once:Function.Bijective (letterAt word)
  map:Hom a (fun j=>value FreeGroup.of (word j))
attribute [instance] QuadraticChart.basisFinite

structure QuadraticFamily (a:I→H) where
  V:Type
  [finite:Fintype V]
  J:V→Type
  [rimsFinite:∀v,Fintype (J v)]
  piece:∀v,QuadraticChart a (J v)
  sheets:ℕ
  positive:0<sheets
  uniform:∀i,total (fun j:(v:V)×J v=>(piece j.1).map.port j.2)
    (fun j=>(piece j.1).map.degree j.2) i=sheets
attribute [instance] QuadraticFamily.finite QuadraticFamily.rimsFinite

variable {B L:Type} [Group B] {a:I→H} {b:L→B}
def QuadraticChart.post {J:Type} (C:QuadraticChart b J) (f:Hom a b):QuadraticChart a J:=
  ⟨C.X,C.word,C.once,f.comp C.map⟩

noncomputable def QuadraticFamily.post [Fintype L] (S:QuadraticFamily b) (f:Hom a b) (n:ℕ) (positive:0<n)
    (sheets:∀i,total f.port f.degree i=n):QuadraticFamily a where
  V:=S.V
  J:=S.J
  piece v:=(S.piece v).post f
  sheets:=n*S.sheets
  positive:=Nat.mul_pos positive S.positive
  uniform i:=by
    classical
    let g (x:(v:S.V)×S.J v):=(S.piece x.1).map.port x.2
    let d (x:(v:S.V)×S.J v):=(S.piece x.1).map.degree x.2
    change total (f.port∘g) (fun x=>f.degree (g x)*d x) i=n*S.sheets
    rw [total_comp]
    have same:(fun j=>f.degree j*total g d j)=(fun j=>f.degree j*S.sheets):=funext fun j=>congrArg (f.degree j*·) (S.uniform j)
    rw [same,←sheets i,sum_over,sum_over,Finset.sum_mul]

variable {G:Type} [Group G] {A:BassSerre.CyclicVertex.CylinderAtlas G} {l:A.Old}
def QuadraticChart.atVertex {J:Type} [Fintype J] (C:QuadraticChart (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z) J):Chart A l:=
  ⟨C.X,J,C.word,C.once,C.map.hom,C.map.faithful,C.map.port,C.map.degree,C.map.positive,C.map.sign,C.map.turn,C.map.reads,C.map.essential⟩

def QuadraticFamily.atVertices (solution:∀l:A.Old,QuadraticFamily (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z)):Family A where
  component l:=(solution l).V
  chart l j:=((solution l).piece j).atVertex
  sheets l:=(solution l).sheets
  positive l:=(solution l).positive
  admissible l:=(solution l).uniform
#print axioms QuadraticFamily.atVertices
#print axioms QuadraticFamily.post
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
