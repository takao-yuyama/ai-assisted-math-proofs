import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticFamilies
import WellNestedWordProblem.RelativeSurfaceMaps.ParallelSurfaces
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {G K H I J Y:Type} [Group G] [Group K] [Group H] [Fintype I] [Fintype J]
variable {r:I→K} {s:I→G} {a:J→H}
def Parallel.rechart (P:Parallel r a) (φ:G→*K) (faithful:Function.Injective φ) (v:I→K)
    (reads:∀i,φ (s i)=v i*r i*(v i)⁻¹):Parallel s a where
  project:=P.project
  onto:=P.onto
  hom:=P.hom.comp φ
  injective:=P.injective.comp faithful
  direction:=P.direction
  turn j:=P.hom (v (P.project j))*P.turn j
  reads j:=by
    change P.hom (φ (s _))=_
    rw [reads,map_mul,map_mul,map_inv,P.reads];group
  live i:=by
    intro k l eq
    let q:=P.hom (v i)
    have at_:(P.hom.comp φ) (s i)=(MulAut.conj q) (P.hom (r i)):=by
      change P.hom (φ (s i))=q*P.hom (r i)*q⁻¹
      rw [reads,map_mul,map_mul,map_inv]
    change ((P.hom.comp φ) (s i))^k=((P.hom.comp φ) (s i))^l at eq
    rw [at_,←map_zpow (MulAut.conj q) (P.hom (r i)) k,←map_zpow (MulAut.conj q) (P.hom (r i)) l] at eq
    exact P.live i ((MulAut.conj q).injective eq)

private def rimIndex:Bool≃Fin 2 where
  toFun b:=if b then 0 else 1
  invFun:=Annulus.plus
  left_inv b:=by cases b <;> rfl
  right_inv i:=by fin_cases i <;> rfl

private abbrev annulusWord (b:Bool):Word Annulus.A:=[(Annulus.a,b)]
private theorem annulus_once:Function.Bijective (letterAt annulusWord):=by
  constructor
  · rintro ⟨b,k⟩ ⟨c,l⟩ eq
    have zero (u:Bool) (i:Fin (annulusWord u).length):i=0:=by
      apply Fin.ext;change i.val=0;have bound:i.val<1:=i.isLt;omega
    rw [zero _ k,zero _ l] at eq ⊢
    have id:b=c:=congrArg Prod.snd eq
    subst c; rfl
  · rintro ⟨x,b⟩
    refine ⟨⟨b,0⟩,?_⟩; change (Annulus.a,b)=(x,b); rw [Annulus.only x]

private theorem annulus_read (b:Bool):value FreeGroup.of (annulusWord b)=Annulus.model.generators.boundary (rimIndex b):=by
  cases b
  · rw [show rimIndex false=1 from rfl,Annulus.at_one];simp [value,annulusWord,lit,signed]
  · rw [show rimIndex true=0 from rfl,Annulus.at_zero];simp [value,annulusWord,lit,signed]

def Hom.rename {U U' T:Type} [Group T] {z:U→T} (f:Hom a z) (e:U'≃U) (z':U'→T) (eq:∀i,z' i=z (e i)):Hom a z' where
  hom:=f.hom
  faithful:=f.faithful
  port:=f.port∘e
  degree:=f.degree∘e
  positive i:=f.positive _
  sign:=f.sign∘e
  turn:=f.turn∘e
  reads i:=(congrArg f.hom (eq i)).trans (f.reads _)
  essential i j x match_ hit:=by
    obtain ⟨same,m⟩:=f.essential (e i) (e j) x match_ hit
    exact ⟨e.injective same,eq j ▸ m⟩

variable [Fintype Y] (w:I→Word Y) (once:Function.Bijective (letterAt w))
variable (P:Parallel (fun i=>value FreeGroup.of (w i)) a)

noncomputable def Parallel.charts:(v:Parts P.project P.onto)→QuadraticChart a (Rims P.project P.onto v)
  | .inl b=>⟨Y,w,once,P.copy b⟩
  | .inr k=>⟨Annulus.A,annulusWord,annulus_once,(P.annulus k).rename rimIndex (fun b=>value FreeGroup.of (annulusWord b)) annulus_read⟩

noncomputable def Parallel.resolveQuadratic:QuadraticFamily a where
  V:=Parts P.project P.onto
  J:=Rims P.project P.onto
  piece:=P.charts w once
  sheets:=2
  positive:=by decide
  uniform i:=by
    have port:(fun j:At P.project P.onto=>((P.charts w once) j.1).map.port j.2)=
      (fun j=>name P.project P.onto j.1 j.2):=by
      funext j; obtain ⟨(b|k),v⟩:=j
      · rfl
      · cases v <;> rfl
    have degree:(fun j:At P.project P.onto=>((P.charts w once) j.1).map.degree j.2)=(fun _=>1):=by
      funext j; obtain ⟨(b|k),v⟩:=j <;> rfl
    rw [port,degree]; exact touches P.project P.onto i

#print axioms Parallel.rechart
#print axioms Parallel.resolveQuadratic
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
