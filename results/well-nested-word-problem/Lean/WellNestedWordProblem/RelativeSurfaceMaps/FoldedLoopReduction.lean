import WellNestedWordProblem.RelativeSurfaceMaps.LabeledLoops
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon 
variable {V E B:Type} (src dst:E→V) (label:E→B)

theorem cons_route {u v:V} {b:B} {s:Bool} {w:Word B}:
    Route src dst label u v ((b,s)::w) ↔ ∃e:E,label e=b ∧ u=initialEnd src dst (e,s) ∧
      Route src dst label (initialEnd src dst (flip (e,s))) v w:=by
  constructor
  · rintro ⟨p,walk,eq⟩
    cases p with
    | nil=>cases eq
    | cons d ds=>
      rcases d with ⟨e,bit⟩
      obtain ⟨head,tail⟩:=List.cons.inj eq
      obtain rfl:bit=s:=congrArg Prod.snd head
      obtain ⟨at_,next⟩:=(trace_cons ..).mp walk
      exact ⟨e,congrArg Prod.fst head,at_,ds,next,tail⟩
  · rintro ⟨e,rfl,rfl,p,walk,rfl⟩
    exact ⟨(e,s)::p,Trace.cons (e,s) p v walk,rfl⟩

variable (folded:Folded src dst label)
include folded in
theorem cancel_head {u v:V} (b:B) (s:Bool) (w:Word B)
    (path:Route src dst label u v ((b,s)::(b,!s)::w)):Route src dst label u v w:=by
  obtain ⟨e,lab,initial,rest⟩:=(cons_route src dst label).mp path
  obtain ⟨f,lab',joins,rest⟩:=(cons_route src dst label).mp rest
  have same:e=f:=by
    cases s
    · exact folded.outgoing e f (lab.trans lab'.symm) joins
    · exact folded.incoming e f (lab.trans lab'.symm) joins
  subst f;subst u
  simpa [WellNestedWordProblem.SurfaceGraph.Polygon.flip] using rest

include folded in
theorem reduced_route {u v:V} {w w':Word B} (path:Route src dst label u v w) (red:FreeGroup.Red w w'):
    Route src dst label u v w':=by
  have step {x y:Word B} (h:FreeGroup.Red.Step x y) {a b':V} (p:Route src dst label a b' x):Route src dst label a b' y:=by
    cases h with
    | @not before after b s=>
      induction before generalizing a with
      | nil=>exact cancel_head src dst label folded b s after p
      | cons d ds ih=>
        rcases d with ⟨i,bit⟩
        obtain ⟨e,l,start,tail⟩:=(cons_route src dst label).mp p
        exact (cons_route src dst label).mpr ⟨e,l,start,ih tail⟩
  induction red with
  | refl=>exact path
  | tail _ h ih=>exact step h ih

include folded in
/-- The reduced ambient word for every loop element admits a lift
with its precise signed edge sequence in the folded graph. -/
theorem reduced_loop [DecidableEq B] (u:V) (g:FreeGroup B) (h:g∈loops src dst label u):
    Route src dst label u u g.toWord:=by
  obtain ⟨w,path,rfl⟩:=h
  have literal:Route src dst label u u (rename label w):=⟨w,path,rfl⟩
  have spelled:FreeGroup.mk (rename label w)=value (spelling (l:=label)) w:=by
    rw [WellNestedWordProblem.GraphPair.Whitehead.mk_eval]
    have eq:WellNestedWordProblem.GraphPair.Whitehead.letter (E:=B)=lit FreeGroup.of:=by
      funext d;rcases d with ⟨b,k⟩;cases k <;> rfl
    change ((rename label w).map WellNestedWordProblem.GraphPair.Whitehead.letter).prod=_
    rw [eq]
    exact rename_value ..
  rw [←spelled,FreeGroup.toWord_mk]
  exact reduced_route src dst label folded literal FreeGroup.reduce.red

#print axioms reduced_loop
end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
