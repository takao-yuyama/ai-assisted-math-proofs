import WNBassCylinderCoreSides
import WellNestedWordProblem.RelativeSurfaceMaps.ActualCoreElevations
import WNGeometryRootedPaths
import WNPlaneRootedTreeAction
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.Geometry.TreeSplitting
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}

theorem fixed_next (a:Action G V t) (g:G) {x y:V} (ne:x≠y) (hx:a.act g x=x) (hy:a.act g y=y):
    ∃u,t.Adj x u ∧ a.act g u=u ∧ (graph t).dist y u+1=(graph t).dist y x:=by
  let X:=graph t
  obtain ⟨u,edge,lower⟩:=WNPlane.TreeAction.down (is_tree t) y x ne
  have edge':X.Adj x (a.act g u):=hx ▸ a.edge g edge
  have form:=distance_invariant a g y u
  rw [hy] at form
  exact ⟨u,edge,WNPlane.TreeAction.down_unique (is_tree t) y x _ _ edge' edge (form ▸ lower) lower,lower⟩

variable (live:LiveEdges a) (cyclic:CyclicEdges a) (m:Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1})
local notation "A" => cylinderAction live cyclic m wp
local notation "D" => Cylinders.tree t (direction live)
variable (tf:∀x:G,IsOfFinOrder x→x=1)
include tf in
theorem physical_center_unique (c d:Center t (direction live)) (g:G) (non:g≠1)
    (left:g∈Fix A (.inr c)) (right:g∈Fix A (.inr d)):c=d:=by
  by_contra diff
  obtain ⟨v,first,fixed,one⟩:=fixed_next A g (fun h=>diff (Sum.inr.inj h)) left right
  obtain ⟨u,cc,_,bad⟩|⟨u,cc,_,eq⟩:=bipartite t (direction live) first
  · cases ‹Sum.inr c=Sum.inl u›
  subst v
  obtain ⟨w,second,holds,two⟩:=fixed_next A g (x:=.inl u) (y:=.inr d) (by simp) fixed right
  obtain ⟨z,e,_,eq⟩|⟨z,e,bad,_⟩:=bipartite t (direction live) second
  · subst w
    have apart:c≠e:=by intro id;subst e;omega
    have seam:=distinct live cyclic m wp tf ((mixed _ _ ..).mp first.symm) ((mixed _ _ ..).mp second) apart
    exact non (Subgroup.mem_bot.mp (seam ▸ (show g∈Fix A (.inr c)⊓Fix A (.inr e) from ⟨left,holds⟩)))
  · cases bad

include tf in
theorem core_center_unique (v:V) (keep:¬Pruning.Terminal D (.inl v))
    (d:Domain (coreAction live cyclic m wp v keep)) (x y:CoreNode live v keep)
    (sx:side live cyclic m wp v keep d (orbitOf (coreAction live cyclic m wp v keep) x)=false)
    (sy:side live cyclic m wp v keep d (orbitOf (coreAction live cyclic m wp v keep) y)=false)
    (g:G) (ne:g≠1) (hx:g∈Fix (coreAction live cyclic m wp v keep) x) (hy:g∈Fix (coreAction live cyclic m wp v keep) y):
    x=y:=by
  rw [located_side] at sx sy
  obtain ⟨c,whereC⟩:=center_site live v keep sx
  obtain ⟨e,whereE⟩:=center_site live v keep sy
  rw [core_fix,whereC] at hx
  rw [core_fix,whereE] at hy
  have eq:=physical_center_unique live cyclic m wp tf c e g ne hx hy
  exact Subtype.ext (Subtype.ext (whereC.trans ((congrArg Sum.inr eq).trans whereE.symm)))
#print axioms core_center_unique
end WellNestedWordProblem.BassSerre.Cylinders
