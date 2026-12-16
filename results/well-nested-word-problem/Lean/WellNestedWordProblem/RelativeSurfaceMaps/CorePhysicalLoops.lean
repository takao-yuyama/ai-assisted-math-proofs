import WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
import WNGraphPairSchreierSheets
import WellNestedWordProblem.RelativeSurfaceMaps.NormalizedRoots
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {V E B:Type} {src dst:E→V} {label:E→B}
structure Seats (H:Subgroup (FreeGroup B)) (src dst:E→V) (label:E→B) where
  site:V→Sheet H
  inj:Function.Injective site
  moves:∀e,advance H (FreeGroup.of (label e)) (site (src e))=site (dst e)
variable {H:Subgroup (FreeGroup B)} (S:Seats H src dst label)
theorem Seats.read_edge (e:Lit E):
    advance H (FreeGroup.mk [(label e.1,e.2)]) (S.site (initialEnd src dst e))=S.site (initialEnd src dst (WellNestedWordProblem.SurfaceGraph.Polygon.flip e)):=by
  rcases e with ⟨e,b⟩
  cases b
  · change advance H ((FreeGroup.of (label e))⁻¹) (S.site (dst e))=S.site (src e)
    rw [←S.moves,←advance_mul,mul_inv_cancel,advance_one]
  · exact S.moves e

theorem Seats.read {u v:V} {w:Word E} (p:Trace src dst u w v):
    advance H (FreeGroup.mk (rename label w)) (S.site u)=S.site v:=by
  induction p with
  | nil v=>exact advance_one H _
  | cons a w v p ih=>
    change advance H (FreeGroup.mk ([(label a.1,a.2)]++rename label w)) _=_
    rw [←FreeGroup.mul_mk,advance_mul,S.read_edge,ih]

theorem cut_trace {u v:V} {w:Word E} (p:Trace src dst u w v) (n:ℕ):
    ∃m,Trace src dst u (w.take n) m ∧ Trace src dst m (w.drop n) v:=by
  induction n generalizing u w with
  | zero=>exact ⟨u,.nil u,p⟩
  | succ n ih=>
    cases p with
    | nil v=>exact ⟨v,.nil v,.nil v⟩
    | cons a w v tail=>
      obtain ⟨m,front,rest⟩:=ih tail
      exact ⟨m,.cons a _ _ front,rest⟩

theorem route_cut {u v:V} {l r:Word B}
    (p:GraphRoutes.Route src dst label u v (l++r)):
    ∃m,GraphRoutes.Route src dst label u m l ∧ GraphRoutes.Route src dst label m v r:=by
  obtain ⟨w,path,eq⟩:=p
  obtain ⟨m,front,rest⟩:=cut_trace path l.length
  refine ⟨m,⟨_,front,?_⟩,⟨_,rest,?_⟩⟩
  · simpa [rename,List.map_take] using congrArg (List.take l.length) eq
  · simpa [rename,List.map_drop] using congrArg (List.drop l.length) eq

variable [DecidableEq B]
theorem peripheral_loop (v:V) (s y:FreeGroup B) (origin:S.site v=atSheet H s) (d:ℕ) (pos:0<d)
    (loop:GraphRoutes.Route src dst label v v (y^d).toWord):
    ∃(u:V)(p:Word E),S.site u=atSheet H (s*conjugator y) ∧ Trace src dst u p u ∧
      rename label p=(List.replicate d (cyclicWord y)).flatten:=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  let stem:=FreeGroup.reduceCyclically.conjugator y.toWord
  let lap:=(List.replicate (n+1) (cyclicWord y)).flatten
  have letters:(y^(n+1)).toWord=stem++(lap++FreeGroup.invRev stem):=by
    rw [FreeGroup.toWord_pow,FreeGroup.reduceCyclically.reduce_flatten_replicate_succ FreeGroup.isReduced_toWord]
    simp [lap,stem,cyclicWord,List.append_assoc]
  rw [letters] at loop
  obtain ⟨u,⟨pre,first,eq1⟩,more⟩:=route_cut loop
  obtain ⟨w,⟨p,middle,eq2⟩,⟨suf,last,eq3⟩⟩:=route_cut more
  have entry:=S.read first
  rw [eq1,origin,advance_at] at entry
  have exit_:=S.read last
  rw [eq3,←FreeGroup.inv_mk] at exit_
  have loc:S.site w=atSheet H (s*conjugator y):=by
    have endSite:=congrArg (advance H (FreeGroup.mk stem)) exit_
    rw [←advance_mul,inv_mul_cancel,advance_one,origin,advance_at] at endSite
    exact endSite
  have equal:w=u:=S.inj (loc.trans entry)
  exact ⟨u,p,entry.symm,equal ▸ middle,eq2⟩

#print axioms peripheral_loop
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
