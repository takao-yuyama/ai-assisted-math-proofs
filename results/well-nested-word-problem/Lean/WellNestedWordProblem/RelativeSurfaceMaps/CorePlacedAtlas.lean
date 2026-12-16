import WellNestedWordProblem.RelativeSurfaceMaps.CorePhysicalLoops
import WellNestedWordProblem.RelativeSurfaceMaps.CayleyElevationAtlas
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {V E B Z I:Type} [DecidableEq B] {H:Subgroup (FreeGroup B)} {src dst:E→V} {label:E→B}
variable (R:Roots H Z I) (s:FreeGroup B) (S:Seats H src dst label)

private theorem own_period (w:Word B) (cyc:FreeGroup.IsCyclicallyReduced w):
    (cyclicWord (FreeGroup.mk w)).length=w.length:=by
  have lens (n:ℕ):FreeGroup.norm ((FreeGroup.mk w)^n)=n*w.length:=by
    rw [FreeGroup.norm,FreeGroup.pow_mk,FreeGroup.toWord_mk,(cyc.flatten_replicate n).isReduced.reduce_eq]
    simp
  have a:=power_norm (FreeGroup.mk w) 0;have b:=power_norm (FreeGroup.mk w) 1
  rw [lens] at a b;omega

noncomputable def transported (i:I):=(MulAut.conj (s⁻¹*R.base i)) (FreeGroup.mk (R.word (R.root i)))
noncomputable def newWord (i:I):=cyclicWord (transported R s i)
theorem new_length (i:I):(newWord R s i).length=(R.word (R.root i)).length:=
  (length_conjugate _ _ _ (show transported R s i= (MulAut.conj _) _ from rfl)).trans (own_period _ (R.reduced _))
theorem new_power (i:I):(transported R s i)^(R.degree i)=s⁻¹*(R.shift i:FreeGroup B)*s:=by
  rw [transported,←map_pow,R.reads,MulAut.conj_apply];group
noncomputable def atBase:Roots H I I where
  word:=newWord R s
  positive i:=by rw [new_length];exact R.positive _
  reduced i:=cyclically_reduced _
  root:=id
  base i:=s*conjugator (transported R s i)
  degree:=R.degree
  positiveDegree:=R.positiveDegree
  shift:=R.shift
  reads i:=by
    let y:=transported R s i
    let m:=FreeGroup.mk (newWord R s i)
    have eq:y=(MulAut.conj (conjugator y)) m:=normalized y
    have pp:y^(R.degree i)=(MulAut.conj (conjugator y)) (m^(R.degree i)):=(congrArg (fun u=>u^(R.degree i)) eq).trans (map_pow _ _ _).symm
    have both:(s⁻¹*(R.shift i:FreeGroup B)*s)=(conjugator y)*(m^(R.degree i))*(conjugator y)⁻¹:=(new_power R s i).symm.trans pp
    change (R.shift i:FreeGroup B)=(s*conjugator y)*m^(R.degree i)*(s*conjugator y)⁻¹
    calc
      _=s*(s⁻¹*(R.shift i:FreeGroup B)*s)*s⁻¹:=by group
      _=_:=by rw [both];group
  separate:=R.separate

structure Tracks (A:Roots H Z I) (S:Seats H src dst label) where
  start:I→V
  paths:I→Word E
  placed:∀i,S.site (start i)=atSheet H (A.base i)
  loop:∀i,Trace src dst (start i) (paths i) (start i)
  spelled:∀i,rename label (paths i)=(List.replicate (A.degree i) (A.word (A.root i))).flatten

/-- The physical circles for the original subgroup intersections, in
any change of basepoint in its embedded Schreier core. -/
theorem traces_exist (base:V) (origin:S.site base=atSheet H s)
    (runs:∀i,GraphRoutes.Route src dst label base base (s⁻¹*(R.shift i:FreeGroup B)*s).toWord):
    Nonempty (Tracks (atBase R s) S):=by
  have some_ (i:I):∃(u:V)(w:Word E),S.site u=atSheet H ((atBase R s).base i) ∧ Trace src dst u w u ∧
      rename label w=(List.replicate (R.degree i) (newWord R s i)).flatten:=by
    have p:=runs i
    rw [←new_power R s i] at p
    exact peripheral_loop S base s _ origin _ (R.positiveDegree i) p
  choose u w site circ name using some_
  exact ⟨⟨u,w,site,circ,name⟩⟩
#print axioms traces_exist
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
