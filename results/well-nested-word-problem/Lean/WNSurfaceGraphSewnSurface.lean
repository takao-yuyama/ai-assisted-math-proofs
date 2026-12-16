import WNSurfaceGraphSewingSeams
import WNSurfaceGraphMultiQuadratic
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Count WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
variable {I E:Type} [Fintype E] {X:I→Type} [Finite (Vert X)] (D:Datum X E)
variable (ls:List E) (no:ls.Nodup) (all:∀e,e∈ls)
abbrev BasedGroup := GroupOf D (inTree D.tree) ls

def ignoreTree {L:Type} [Group L] (d:Based D L) : Full D L :=
  ⟨d.vertex,d.seam,d.gluing,fun _ h=>h.elim⟩

include no in
/-- The finite graph of free spines obtained by sewing opposite oriented
boundary words has a closed positive-genus surface subgroup when the
spines form an orientable quadratic system and their seams have infinite order. -/
theorem sewn_surface (root:E) (quad:Quadratic (rows D (inTree D.tree) ls).flatten)
    (live:∀e,¬IsOfFinOrder (value ((generated D (inTree D.tree) ls all).vertex (D.src e)) (D.front e))) :
    ∃g,0<g ∧ ∃f:SurfaceMCFG.Cayley.Vertex g→*BasedGroup D ls,Function.Injective f := by
  let m:=wordModel D (fun _=>False) ls all
  let n:=wordModel D (inTree D.tree) ls all
  let t:=seamData m
  let retract:=extend m (ignoreTree D n.gen)
  have eq : m.gen.post retract=ignoreTree D n.gen := extension ..
  have nontrivial (e:E) : ¬IsOfFinOrder (t.rim e) := by
    intro small
    apply live e
    have maps : retract (t.rim e)=value (n.gen.vertex (D.src e)) (D.front e) := by
      rw [seam_rim,←val_map]
      exact congrArg (fun v:Full D _=>value (v.vertex (D.src e)) (D.front e)) eq
    change IsOfFinOrder (value (n.gen.vertex (D.src e)) (D.front e)); rw [←maps]
    obtain ⟨k,hk,id⟩:=small.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by rw [←map_pow,id,map_one]⟩
  have balanced (a:Vert X→Lamp) : ∏e,FreeGroup.lift a (t.first e)=∏e,FreeGroup.lift a (t.second e) := by
    simpa [t,seamData,map_inv,lift_word] using total_rows (D:=D) ls no all quad a
  have nf := t.not_free root (realizing m) balanced nontrivial
  apply surface_of_nonfree _ quad
  intro h; let _:=h; exact nf (full_free m n)

#print axioms sewn_surface
end WellNestedWordProblem.SurfaceGraph.Sewing
