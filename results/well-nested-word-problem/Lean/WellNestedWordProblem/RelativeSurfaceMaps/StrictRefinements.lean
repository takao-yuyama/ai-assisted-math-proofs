import WellNestedWordProblem.RelativeSurfaceMaps.SubtreeProjection
import WellNestedWordProblem.RelativeSurfaceMaps.CylinderEllipticity
import WNPlaneHyperbolicTorsion

namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement
open MullerSchupp.GroupTree WNPlane WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V W:Type} [Group G] {t:Rooted V} {s:Rooted W}
def Elliptic (a:Action G V t) (H:Subgroup G):Prop:=∃v,H≤Fix a v

theorem translated (a:Action G V t) (H:Subgroup G) (g:G) :
    Elliptic a (H.map (MulAut.conj g).toMonoidHom) ↔ Elliptic a H:=by
  constructor
  · rintro ⟨v,fixed⟩
    refine ⟨a.act g⁻¹ v,fun h hh=>?_⟩
    have f:a.act (g*h*g⁻¹) v=v:=fixed (show (MulAut.conj g) h∈H.map (MulAut.conj g).toMonoidHom from ⟨h,hh,rfl⟩)
    change a.act h (a.act g⁻¹ v)=a.act g⁻¹ v
    rw [←BassSerre.act_mul,show h*g⁻¹=g⁻¹*(g*h*g⁻¹) by group,BassSerre.act_mul,f]
  · rintro ⟨v,fixed⟩
    refine ⟨a.act g v,?_⟩
    rintro _ ⟨h,hh,rfl⟩
    change a.act (g*h*g⁻¹) (a.act g v)=a.act g v
    rw [←BassSerre.act_mul,show g*h*g⁻¹*g=g*h by group,BassSerre.act_mul,show a.act h v=v from fixed hh]

/-- The elliptic subgroups strictly decrease in a refinement when
one local relative tree has no common fixed vertex for the old
stabilizer. A vertex fixed outside the substituted tree would project
to a common fixed vertex inside it. -/
theorem strict (a:Action G V t) (b:Action G W s) (collapse:W→V)
    (commutes:∀g w,collapse (b.act g w)=a.act g (collapse w))
    (v:V) (nonempty:(collapse ⁻¹' {v}).Nonempty)
    (conn:((WellNestedWordProblem.Geometry.TreeSplitting.graph s).induce (collapse ⁻¹' {v})).Preconnected)
    (split:∀w,collapse w=v→¬Fix a v≤Fix b w):
    (∀H,Elliptic b H→Elliptic a H) ∧ Elliptic a (Fix a v) ∧ ¬Elliptic b (Fix a v):=by
  refine ⟨?_,⟨v,le_rfl⟩,?_⟩
  · rintro H ⟨w,f⟩
    exact ⟨collapse w,fun g hg=>(commutes g w).symm.trans (congrArg collapse (f hg))⟩
  · rintro ⟨w,f⟩
    have stable:∀g∈Fix a v,∀x∈collapse ⁻¹' {v},b.act g x∈collapse ⁻¹' {v}:=by
      intro g hg x hx
      change collapse x=v at hx
      change collapse (b.act g x)=v
      rw [commutes,hx];exact hg
    obtain ⟨y,hy,fy⟩:=SubtreeProjection.fixed_in_subtree b (Fix a v) _ nonempty conn stable w f
    exact split y hy fy

/-- For a fixed finite ball, there can be only finitely many strict
refinements losing a vertex group generated up to conjugacy inside
that ball. The tested subgroups are actual closures of subsets. -/
theorem no_bounded_chain (B:Finset G) (W:ℕ→Type) (s:∀i,Rooted (W i)) (a:∀i,Action G (W i) (s i))
    (drops:∀i H,Elliptic (a (i+1)) H→Elliptic (a i) H)
    (lost:∀i,∃v:W i,¬Elliptic (a (i+1)) (Fix (a i) v) ∧
      ∃(g:G)(S:Finset G),S⊆B ∧ Fix (a i) v=(Subgroup.closure (S:Set G)).map (MulAut.conj g).toMonoidHom):
    False:=by
  classical
  let available (i:ℕ):=B.powerset.filter (fun S:Finset G=>Elliptic (a i) (Subgroup.closure (S:Set G)))
  have dec (i:ℕ): (available (i+1)).card<(available i).card:=by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro S h
      obtain ⟨inB,e⟩:=Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨inB,drops i _ e⟩
    · obtain ⟨v,gone,g,S,sub,eq⟩:=lost i
      have has:Elliptic (a i) (Fix (a i) v):=⟨v,le_rfl⟩
      rw [eq,translated] at has gone
      have now:S∈available i:=by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_powerset.mpr sub,has⟩
      intro same
      rw [←same] at now
      exact gone (Finset.mem_filter.mp now).2
  have bounded (i:ℕ):(available i).card+i≤(available 0).card:=by
    induction i with
    | zero=>simp
    | succ i ih=>have:=dec i;omega
  have:=bounded ((available 0).card+1)
  omega

#print axioms strict
#print axioms no_bounded_chain
end WellNestedWordProblem.RelativeSurfaceMaps.Refinement
