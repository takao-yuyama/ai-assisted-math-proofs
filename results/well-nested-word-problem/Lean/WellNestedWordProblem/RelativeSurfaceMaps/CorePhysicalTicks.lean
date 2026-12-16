import WellNestedWordProblem.RelativeSurfaceMaps.CorePlacedAtlas
import WellNestedWordProblem.RelativeSurfaceMaps.CoreAxisLabels
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {B V E Z I:Type} [DecidableEq B] {H:Subgroup (FreeGroup B)} {src dst:E→V} {label:E→B}
variable {R:Roots H Z I} {S:Seats H src dst label} (T:Tracks R S)

omit [DecidableEq B] in
theorem repeated_prefix (w:Word B) (pos:0<w.length) (d k:ℕ) (lim:k≤d*w.length):
    Cyclic.vertex w k=FreeGroup.mk (((List.replicate d w).flatten).take k):=by
  induction d generalizing k with
  | zero=>have z:k=0:=by omega
          subst k;simp [Cyclic.vertex]
  | succ d ih=>
    rw [List.replicate_succ,List.flatten_cons]
    by_cases small:k≤w.length
    · rw [List.take_append_of_le_length small,Cyclic.prefix_vertex w k small]
    · let n:=k-w.length
      have eq:k=w.length+n:=by dsimp [n];omega
      have cap:n≤d*w.length:=by rw [Nat.succ_mul] at lim;omega
      have z:(k:ℤ)=(n:ℤ)+1*(w.length:ℤ):=by exact_mod_cast (show k=n+1*w.length by omega)
      rw [z,Cyclic.shift w pos,zpow_one,ih n cap,eq,List.take_length_add_append,←FreeGroup.mul_mk]

namespace Tracks
theorem width (i:I):(T.paths i).length=R.elevations.span i:=by
  have h:=congrArg List.length (T.spelled i)
  simpa [rename,Roots.elevations] using h

abbrev Tick:=(i:I)×Fin (R.elevations.span i)
def literal (i:I) (k:Fin (R.elevations.span i)):Lit E:=(T.paths i)[k.val]'(by rw [T.width];exact k.isLt)

theorem prefix_at (i:I) (k:ℕ) (cap:k≤R.elevations.span i):
    (R.line i).at_ k=R.base i*FreeGroup.mk (rename label ((T.paths i).take k)):=by
  have wk:=congrArg (List.take k) (T.spelled i)
  change R.base i*Cyclic.vertex (R.word (R.root i)) k=_
  rw [repeated_prefix _ (R.positive _) (R.degree i) k cap,←wk]
  simp [rename,List.map_take]

theorem edge_site (i:I) (k:Fin (R.elevations.span i)):
    atSheet H ((R.line i).at_ k.val)=S.site (initialEnd src dst (T.literal i k)):=by
  obtain ⟨m,front,back⟩:=cut_trace (T.loop i) k.val
  have small:k.val<(T.paths i).length:=by rw [T.width];exact k.isLt
  rw [List.drop_eq_getElem_cons small] at back
  have eq:=((trace_cons ..).mp back).1
  have entry:=S.read front
  rw [T.placed,advance_at,←T.prefix_at i k.val k.isLt.le,eq] at entry
  exact entry

theorem edge_step (i:I) (k:Fin (R.elevations.span i)):
    (R.line i).step k.val=FreeGroup.mk [(label (T.literal i k).1,(T.literal i k).2)]:=by
  have small:k.val<(T.paths i).length:=by rw [T.width];exact k.isLt
  have m:=(R.line i).move (k.val:ℤ)
  rw [←Nat.cast_succ,T.prefix_at i (k.val+1) k.isLt,T.prefix_at i k.val k.isLt.le,List.take_succ_eq_append_getElem small] at m
  have spell:rename label ((T.paths i).take k.val++[(T.paths i)[k.val]])=rename label ((T.paths i).take k.val)++[(label (T.literal i k).1,(T.literal i k).2)]:=by simp only [rename,List.map_append,List.map_cons,List.map_nil,literal]
  rw [spell,←FreeGroup.mul_mk,←mul_assoc] at m
  exact (mul_left_cancel m).symm

#print axioms edge_site
#print axioms edge_step
end Tracks
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
