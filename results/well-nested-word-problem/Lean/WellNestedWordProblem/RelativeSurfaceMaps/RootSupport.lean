import WellNestedWordProblem.RelativeSurfaceMaps.ActualCoreElevations
import WellNestedWordProblem.RelativeSurfaceMaps.CoreIndexBound
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeComplexity
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps.AxisCore WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance
variable {B V L:Type} [DecidableEq B] {t:Rooted V} {a:Action (FreeGroup B) V t} (A:Atlas a)
variable (root:L→FreeGroup B)
def Supported:Prop:=∀c:A.Center,∃(j:L)(g:FreeGroup B)(n:ℤ),(A.root c:FreeGroup B)=MulAut.conj g (root j^n)
noncomputable def wordAt (q:L×Bool):=cyclicWord (signed q.2 (root q.1))
noncomputable def supportPeriod [Fintype L]:=∏q:L×Bool,(wordAt root q).length

theorem oriented_power (x:FreeGroup B) (n:ℤ):x^n=(signed (decide (0≤n)) x)^n.natAbs:=by
  cases n with
  | ofNat n=>simp [signed]
  | negSucc n=>simp [signed,zpow_negSucc,inv_pow]

noncomputable def supportedRoots (good:∀l,root l≠1) (clean:A.DistinctCenters) (support:A.Supported root) (o:A.Old):
    Roots (Fix a (A.domain.point o.val)) (L×Bool) (A.Port o):=by
  classical
  choose key turn exp where_ using support
  let d (c:A.Center):=Int.natAbs (exp c)
  let index (c:A.Center):L×Bool:=(key c,decide (0≤exp c))
  let z (c:A.Center):=signed (index c).2 (root (index c).1)
  let g (c:A.Center):=turn c*conjugator (z c)
  have dp (c:A.Center):0<d c:=by
    have non:exp c≠0:=by
      intro eq
      have trivial:(A.root c:FreeGroup B)=1:=by simpa [eq] using where_ c
      exact A.infinite c (trivial ▸ IsOfFinOrder.one)
    exact Int.natAbs_pos.mpr non
  have attaches (c:A.Center):(A.root c:FreeGroup B)=(MulAut.conj (g c)) ((FreeGroup.mk (wordAt root (index c)))^d c):=by
    let y:=FreeGroup.mk (wordAt root (index c))
    have eq:z c=(MulAut.conj (conjugator (z c))) y:=normalized _
    have pow:(z c)^d c=(MulAut.conj (conjugator (z c))) (y^d c):=(congrArg (fun x=>x^d c) eq).trans (map_pow _ _ _).symm
    rw [where_ c,oriented_power]
    change (MulAut.conj (turn c)) ((z c)^d c)=(MulAut.conj (g c)) (y^d c)
    rw [pow];simp only [g,MulAut.conj_apply];group
  refine {
    word:=wordAt root
    positive:=fun q=>positive_word _ ?_
    reduced:=fun q=>cyclically_reduced _
    root:=fun i=>index (A.target ⟨o,i⟩)
    base:=fun i=>across A.domain o.val i*g (A.target ⟨o,i⟩)
    degree:=fun i=>d (A.target ⟨o,i⟩)*A.index ⟨o,i⟩
    positiveDegree:=fun i=>Nat.mul_pos (dp _) (A.positive _ _)
    shift:=A.positiveRim o
    reads:=fun i=>?_
    separate:=A.positive_separate o clean}
  · cases bit:q.2 <;>simp [signed,bit,good q.1]
  · let c:=A.target ⟨o,i⟩
    rw [A.positive_attached,attaches,pow_mul,←map_pow]
    simp only [MulAut.conj_apply];group

theorem period_eq [Fintype L] (good:∀l,root l≠1) (clean:A.DistinctCenters) (support:A.Supported root) (o:A.Old):
    (A.supportedRoots root good clean support o).commonLength=supportPeriod root:=rfl

theorem signed_irreducible {J Y K:Type} [Group K] [DecidableEq Y] (f:K≃*FreeGroup Y)
    (v:J→K) (sign:J→Bool) (irr:¬HasFreeSplitting (fun j=>(f (v j)).toWord)):
    ¬HasFreeSplitting (fun j=>(f (signed (sign j) (v j))).toWord):=by
  rintro ⟨P,Q,p,q,pn,qn,ψ,rep⟩
  apply irr
  refine ⟨P,Q,p,q,pn,qn,ψ,fun i=>?_⟩
  obtain ⟨g,at_⟩:=rep i
  refine ⟨g,?_⟩
  simp only [←mk_eval,FreeGroup.mk_toWord] at at_ ⊢
  cases s:sign i
  · simp only [s,signed,Bool.false_eq_true,ite_false,map_inv] at at_
    have inverse (F:Subgroup (Monoid.Coprod P Q)) (h:g⁻¹*(ψ (f (v i)))⁻¹*g∈F):g⁻¹*ψ (f (v i))*g∈F:=by simpa [mul_assoc] using F.inv_mem h
    exact at_.imp (inverse _) (inverse _)
  · simpa only [s,signed,ite_true] using at_
#print axioms supportedRoots
#print axioms signed_irreducible
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
