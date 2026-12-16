import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCutTraces

/-! Geodesic segments shorter than the requested separation
scale cross any single finite-cover hyperplane at most once. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

theorem sparse [Fintype L] (ir:∀a,¬E a a) (R:Nat):∃N:FiniteIndexNormalSubgroup (Artin E),
    let π:=QuotientGroup.mk' N.toSubgroup
    ∀(g:Artin E) {x y:V×(Artin E⧸N.toSubgroup)} {w hs},x.2=π g→
      Traces (finiteCover X π) x w y hs→Minimal E w→w.length≤R→hs.Nodup:=by
  classical
  obtain ⟨N,wide⟩:=spread_cover X R
  let π:=QuotientGroup.mk' N.toSubgroup
  let Y:=finiteCover X π
  have same (a:L) (h:Hyperplane Y) (g k:Artin E) (v:Witness X π h a g) (u:Witness X π h a k)
      (near:(wordMetric E).d g k≤R):(QuotientGroup.mk g:Index E a)=QuotientGroup.mk k:=by
    obtain ⟨x₁,y₁,e,ee⟩:=v
    obtain ⟨x₂,y₂,f,ef⟩:=u
    exact wide a g k _ _ _ _ e f (ee.trans ef.symm) near
  refine ⟨N,?_⟩
  dsimp only
  intro g x y w hs start trace m small
  induction trace generalizing g with
  | nil=>exact List.nodup_nil
  | @cons x z y d t hs e tr ih=>
    obtain ⟨a,s⟩:=d
    obtain ⟨first,next⟩:=crossing_witness X π g s a start e
    let h:=crossed Y s a x z e
    apply List.nodup_cons.mpr
    refine ⟨?_,ih _ next (tail_minimal E m) (by simpa using (Nat.le_trans (Nat.le_succ t.length) small))⟩
    intro inside
    obtain ⟨p,q,b,split,hit⟩:=find_crossing X π (g*letter E (a,s)) next tr h inside
    have gen:DoubleDot.color Y h=a:=DoubleDot.color_crossed Y s a e
    change t=p++(DoubleDot.color Y h,b)::q at split
    change Witness X π h (DoubleDot.color Y h) (origin E (DoubleDot.color Y h) (g*letter E (a,s)*eval E p) b) at hit
    rw [gen] at split hit
    subst t
    have sub:Minimal E ((a,s)::(p++[(a,b)])):=by
      apply minimal_subword E [] ((a,s)::(p++[(a,b)])) q
      simpa only [List.nil_append,List.cons_append,List.append_assoc] using m
    have bound:p.length+2≤R:=by simp only [List.length_cons,List.length_append] at small;omega
    have eq:=same a h _ _ first hit ((origins_distance E a g s b p).trans bound)
    exact no_repeat E a (ir a) g s b p sub eq

#print axioms sparse
end
end WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal
