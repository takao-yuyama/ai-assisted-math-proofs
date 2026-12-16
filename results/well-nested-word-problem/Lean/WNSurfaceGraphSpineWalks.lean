import WNSurfaceGraphIndexedTrees
import WNSurfaceGraphSpineFibers
namespace WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Ribbon Function
variable {V E H T:Type} [Group H] (src dst:E→V)

inductive Trace : V→Word E→V→Prop
  | nil (v:V) : Trace v [] v
  | cons (a:Lit E) (w:Word E) (v:V) (tail:Trace (initialEnd src dst (Polygon.flip a)) w v) :
      Trace (initialEnd src dst a) (a::w) v

theorem trace_cons (a:Lit E) (w:Word E) (u v:V) :
    Trace src dst u (a::w) v ↔ u=initialEnd src dst a ∧ Trace src dst (initialEnd src dst (Polygon.flip a)) w v := by
  constructor
  · intro p; cases p with | cons _ _ _ tail=>exact ⟨rfl,tail⟩
  · rintro ⟨rfl,tail⟩; exact .cons a w v tail

theorem read_path (s:Equiv.Perm T) (a:T→Lit E) (v:T→V)
    (first:∀q,initialEnd src dst (a q)=v q) (last:∀q,initialEnd src dst (Polygon.flip (a q))=v (s q))
    (n:ℕ) (q:T) : Trace src dst (v q) (List.ofFn (fun i:Fin n=>a (s^[i.val] q))) (v (s^[n] q)) := by
  induction n generalizing q with
  | zero=>exact .nil _
  | succ n ih=>
    rw [List.ofFn_succ,trace_cons]
    exact ⟨(first q).symm,by simpa only [last,iterate_succ_apply,Fin.val_succ,Fin.val_zero,iterate_zero_apply] using ih (s q)⟩

theorem rows_trace [Finite T] (s:Equiv.Perm T) (a:T→Lit E) (v:T→V)
    (first:∀q,initialEnd src dst (a q)=v q) (last:∀q,initialEnd src dst (Polygon.flip (a q))=v (s q))
    (c:Cycles s) : Trace src dst (v (WellNestedWordProblem.SurfaceGraph.Ribbon.base s c)) (rows s a c) (v (WellNestedWordProblem.SurfaceGraph.Ribbon.base s c)) := by
  simpa only [rows,tick,clock,iterate_minimalPeriod] using read_path src dst s a v first last (clock s c) (WellNestedWordProblem.SurfaceGraph.Ribbon.base s c)

theorem trace_owner {u v:V} {w:Word E} (path:Trace src dst u w v) : ∀a∈w,owns src dst a.1=component src dst u := by
  induction path with
  | nil=>simp
  | cons a w v tail ih=>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|rest
    · exact owns_literal src dst _
    · exact (ih b rest).trans ((owns_literal src dst (Polygon.flip a)).symm.trans (owns_literal src dst a))

theorem nil_eq {u v:V} (p:Trace src dst u [] v) : u=v := by cases p; rfl

theorem narrow_trace (c:Cluster src dst) (u v:c) (w:Word (LocalEdges src dst c))
    (old:Trace src dst u.val (rename Subtype.val w) v.val) :
    Trace (nearEnd src dst c) (farEnd src dst c) u w v := by
  have loc (a:Lit (LocalEdges src dst c)) :
      (initialEnd (nearEnd src dst c) (farEnd src dst c) a).val=initialEnd src dst (a.1.val,a.2) := by
    rcases a with ⟨e,b⟩; cases b <;> rfl
  induction w generalizing u with
  | nil=>
    change Trace src dst u.val [] v.val at old
    have equal:u=v:=Subtype.ext (nil_eq src dst old)
    rw [equal]; exact .nil _
  | cons a w ih=>
    change Trace src dst u.val ((a.1.val,a.2)::rename Subtype.val w) v.val at old
    obtain ⟨h,rest⟩:=(trace_cons ..).mp old
    apply (trace_cons ..).mpr
    exact ⟨Subtype.ext (h.trans (loc a).symm),ih _ (by rw [loc]; exact rest)⟩

theorem trace_eval (t:Choice src dst) (f:E→H) {a b:V} {w:Word E} (path:Trace src dst a w b) :
    value (fun x:NonTree t=>reduced t f x.val) (contract t w)=gauge t f a*value f w*(gauge t f b)⁻¹ := by
  rw [eval_contract]
  induction path with
  | nil=>simp
  | cons s w b tail ih=>rw [val_cons,transports,ih,val_cons]; group

#print axioms trace_eval
end WellNestedWordProblem.SurfaceGraph.Spanning
