import WellNestedWordProblem.CubicalGeometry.ExactPatternComposition
import WellNestedWordProblem.CubicalGeometry.QuotientFamilyGeometry
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]

noncomputable def patternCost (m:Marking ev) (w:Pattern G I):Nat:=(w.map (Sum.elim m.norm.len (fun _=>1))).sum

private theorem restore {F:Family H} {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}
    (f:Filling F K bad) {s:List (Factor H)} {ys:List G}
    (parts:List.Forall₂ (fun a g=>g∈factorSet (QuotientGroup.mk' f.kernel) K a) s ys) :
    ∃r:List (Factor H),r.map Factor.tag=s.map Factor.tag ∧ r.map factorValue=ys:=by
  induction parts with
  | nil=>exact ⟨[],rfl,rfl⟩
  | @cons a y _ _ ok _ ih=>
    obtain ⟨r,tags,vals⟩:=ih
    rcases a with g|⟨i,h⟩
    · have same:y=g:=ok
      exact ⟨.inl g::r,by simp [tags],by simp [factorValue,same,vals]⟩
    · obtain ⟨u,eq,_,_⟩:=ok
      exact ⟨.inr ⟨i,u⟩::r,by simp [Factor.tag,tags],by simp [factorValue,eq,vals]⟩

theorem ProductsPreserved.patterns {m:Marking ev} {F:Family H} {K:(i:I)→Subgroup (H i)}
    {bad:(c:F.configs)→Finset (setwise G c.val)} {f:Filling F K bad} {n:Nat} (p:ProductsPreserved m F f n)
    (w:Pattern G I) (short:patternCost m w≤n) :
    Values H w (QuotientGroup.mk' f.kernel) → Feasible H w:=by
  rintro ⟨s,rfl,kill⟩
  have cost (a:Factor H):factorCost m a=Sum.elim m.norm.len (fun _=>1) (Factor.tag a):=by
    rcases a with _|⟨_,_⟩ <;> rfl
  have bound:(s.map (factorCost m)).sum≤n:=by simpa [patternCost,List.map_map,Function.comp_def,←cost] using short
  obtain ⟨ys,parts,one⟩:=p s bound ((QuotientGroup.eq_one_iff _).mp kill)
  obtain ⟨r,tag,value⟩:=restore f parts
  exact ⟨r,tag,by rwa [value]⟩

theorem ProductsPreserved.exact_pattern {m:Marking ev} {F:Family H} {K:(i:I)→Subgroup (H i)}
    {bad:(c:F.configs)→Finset (setwise G c.val)} {f:Filling F K bad} {n:Nat} (p:ProductsPreserved m F f n)
    (w:Pattern G I) (short:patternCost m w≤n) : ExactPattern H w (QuotientGroup.mk' f.kernel):=by
  intro s tags killed
  let π:=QuotientGroup.mk' f.kernel
  have cost (a:Factor H):factorCost m a=Sum.elim m.norm.len (fun _=>1) (Factor.tag a):=by
    rcases a with _|⟨_,_⟩ <;> rfl
  have bound:(s.map (factorCost m)).sum≤n:=by simpa [patternCost,←tags,List.map_map,Function.comp_def,←cost] using short
  obtain ⟨ys,parts,one⟩:=p s bound ((QuotientGroup.eq_one_iff _).mp killed)
  obtain ⟨r,tag,values⟩:=restore f parts
  refine ⟨r,tag.trans tags,by rwa [values],?_⟩
  change (r.map factorValue).map π=(s.map factorValue).map π
  rw [values]
  clear tag values r one bound killed tags
  induction parts with
  | nil=>rfl
  | @cons a y _ _ ok _ ih=>
    have eq:π y=π (factorValue a):=by
      rcases a with g|⟨i,h⟩
      · exact congrArg π (show y=g from ok)
      · obtain ⟨_,_,_,eq⟩:=ok; exact eq
    simp [eq,ih]

end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.ProductsPreserved.patterns
