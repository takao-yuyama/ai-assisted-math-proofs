import WellNestedWordProblem.RelativeSurfaceMaps.FiniteSchreierBall

namespace WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets
variable {B:Type} [DecidableEq B] [Finite B] (H:Subgroup (FreeGroup B)) (R:ℕ)

theorem spans_ball:∃t:Choice (src H R) (dst H R),t.tree.root=base H R:=by
  apply GraphRoutes.spanning
  have hit (v:V H R):(links (src H R) (dst H R)).Reachable (base H R) v:=by
    obtain ⟨g,small,eq⟩:=v.property
    obtain rfl:state H R g small=v:=Subtype.ext eq
    exact GraphRoutes.connected _ _ _ (based_trace H R g small)
  exact fun u v=>(hit u).symm.trans (hit v)

def readSheets:FreeGroup B→*Equiv.Perm (Sheet H) where
  toFun g:=travel H g⁻¹
  map_one':=by ext q;change advance H (1:FreeGroup B)⁻¹ q=q;simp
  map_mul' g h:=by ext q;change advance H (g*h)⁻¹ q=advance H g⁻¹ (advance H h⁻¹ q);rw [mul_inv_rev,advance_mul]

theorem state_base {g:FreeGroup B} (small:FreeGroup.norm g≤R):state H R g small=base H R ↔ g∈H:=by
  change (⟨_,_⟩:V H R)=⟨_,_⟩ ↔ _
  rw [Subtype.ext_iff]
  change atSheet H g=atSheet H 1 ↔ _
  rw [same];simp

theorem image_le (t:Choice (src H R) (dst H R)) (rt:t.tree.root=base H R):
    (embedding (l:=label H R) t).range≤H:=by
  have edge (e:E H R):readSheets H (FreeGroup.of (label H R e)) (dst H R e).val=(src H R e).val:=by
    change advance H (FreeGroup.of (label H R e))⁻¹ (advance H (FreeGroup.of (label H R e)) _)=_
    rw [←advance_mul,mul_inv_cancel,advance_one];rfl
  rintro g ⟨z,rfl⟩
  have fixed:=based_fixes t (label H R) (readSheets H) Subtype.val edge z
  rw [rt] at fixed
  let g:=embedding (l:=label H R) t z
  change atSheet H (1*g⁻¹)=atSheet H 1 at fixed
  simpa using (same H).mp fixed

/-- A finitely generated subgroup is the image of an actual finite
folded graph of labelled Schreier edges. Every prescribed ambient
word of length at most R ending in H lifts to its own signed edge
word based at the chosen vertex. -/
theorem realizes (fg:H.FG) (r:ℕ):∃R≥r,∃t:Choice (src H R) (dst H R),t.tree.root=base H R ∧
    Folded (src H R) (dst H R) (label H R) ∧ (embedding (l:=label H R) t).range=H ∧
      ∀g∈H,∀h:FreeGroup.norm g≤R,Traces H R (base H R) (base H R) g.toWord:=by
  classical
  obtain ⟨S,gen⟩:=fg
  let max_:=S.sup FreeGroup.norm
  let R:=max r max_
  have small (g:FreeGroup B) (hg:g∈S):FreeGroup.norm g≤R:=(Finset.le_sup hg).trans (le_max_right ..)
  obtain ⟨t,root⟩:=spans_ball H R
  have loops (g:FreeGroup B) (inside:g∈H) (h:FreeGroup.norm g≤R):Traces H R (base H R) (base H R) g.toWord:=by
    simpa only [(state_base H R h).mpr inside] using based_trace H R g h
  refine ⟨R,le_max_left ..,t,root,folded H R,le_antisymm (image_le H R t root) ?_,loops⟩
  apply gen.ge.trans
  apply (Subgroup.closure_le _).mpr
  intro g hg
  have mem:g∈H:=gen ▸ Subgroup.subset_closure hg
  have trace:=GraphRoutes.reads _ _ _ t (loops g mem (small g hg))
  change g∈(embedding (l:=label H R) t).range
  simpa only [←root,gauge_root,one_mul,inv_one,mul_one,←mk_eval,FreeGroup.mk_toWord] using trace

#print axioms realizes
end WellNestedWordProblem.RelativeSurfaceMaps.SchreierBall
