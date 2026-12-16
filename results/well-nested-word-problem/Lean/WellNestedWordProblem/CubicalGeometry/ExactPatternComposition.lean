import WellNestedWordProblem.CubicalGeometry.QuotientPatterns

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G A B I:Type} [GroupLaw G] [GroupLaw A] [Group B]

def entries {C:Type} [Group C] {H:I→Subgroup G} (π:G→*C) (s:List (Factor H)):List C:=
  (s.map factorValue).map π

def ExactPattern {C:Type} [Group C] (H:I→Subgroup G) (w:Pattern G I) (π:G→*C):Prop:=
  ∀s:List (Factor H),s.map Factor.tag=w → π (s.map factorValue).prod=1 →
    ∃r:List (Factor H),r.map Factor.tag=w ∧ (r.map factorValue).prod=1 ∧ entries π r=entries π s

theorem ExactPattern.id (H:I→Subgroup G) (w:Pattern G I):ExactPattern H w (MonoidHom.id G):=
  fun s tags one=>⟨s,tags,one,rfl⟩

theorem ExactPattern.feasible {C:Type} [Group C] {H:I→Subgroup G} {w:Pattern G I} {π:G→*C}
    (h:ExactPattern H w π):Values H w π → Feasible H w:=by
  rintro ⟨s,tag,one⟩
  obtain ⟨r,hr,prod,_⟩:=h s tag one
  exact ⟨r,hr,prod⟩

theorem ExactPattern.comp {H:I→Subgroup G} {π:G→*A} {θ:A→*B} {w:Pattern G I}
    (first:ExactPattern H w π) (second:ExactPattern (fun i=>(H i).map π) (pushPattern π w) θ):
    ExactPattern H w (θ.comp π):=by
  intro s tags killed
  let t:=s.map (Factor.project H π)
  have ttag:t.map Factor.tag=pushPattern π w:=by
    simp [t,pushPattern,←tags,List.map_map,Function.comp_def,Factor.project_tag]
  have transform (z:List (Factor H)):(z.map (Factor.project H π)).map factorValue=entries π z:=by
    simp [entries,List.map_map,Function.comp_def,Factor.project_value]
  have tp:θ (t.map factorValue).prod=1:=by
    simpa [t,transform,entries,map_list_prod,Function.comp_def] using killed
  obtain ⟨u,tu,pu,eu⟩:=second t ttag tp
  obtain ⟨r,rt,rfl⟩:=liftFactors H π w u tu
  have pr:π (r.map factorValue).prod=1:=by simpa [transform,entries,map_list_prod] using pu
  obtain ⟨z,zt,zprod,zv⟩:=first r rt pr
  refine ⟨z,zt,zprod,?_⟩
  have projected (l:List (Factor H)):entries (θ.comp π) l=(entries π l).map θ:=by
    simp [entries,List.map_map,Function.comp_def]
  rw [projected,projected,zv]
  simpa only [entries,t,transform] using eu
end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.ExactPattern.comp
