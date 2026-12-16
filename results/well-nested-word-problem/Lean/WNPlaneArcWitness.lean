import WNPlaneCircuitVertices
import WNPlaneRedScreens

/-! A real generic red piece, evaluation family and literal red
intervals give the signed arc witness; only the reading of the two
endpoints of each actual blue gap remains as a grammar-specific input. -/
namespace WNPlane.EvaluationProduct
open OrientedCosets VirtualCentralizer WellNestedWordProblem.EndpointCover WellNestedWordProblem.EndpointFreeProduct
open WellNestedWordProblem.Geometry WellNestedWordProblem.EndpointArcs RowProducts
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I U T X:Type} [Group F] [Group G] {r:ℕ}

theorem arc_witness [Group.FG F] (tf:TorsionFiniteWP) {ev:U→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (vc:VCCommensurators G) (A:Axes.System G) (f:I→F→*G) (prep:Adapted A f)
    (w:Fin r→List (Letter F (Moving f) A.Dir)) (c:Fin r→G) (u:X→Fin r→G) (Q:Set X)
    (gen:Generic (fun l:Line A => l.val)
      (fun p:Fin r×Fin r => fun x => (rowsOf c u p.1 x)⁻¹*rowsOf c u p.2 x) Q)
    (pool:Finset (Test (Line A) G)) (screen:Screened A pool (rowsOf c u) Q)
    (D:Distance G) (left:∀g a b:G,D.d (g*a) (g*b)=D.d a b) (K C:ℕ)
    (near:∀t∈pool,∀g:G,t.holds Subtype.val g→D.d 1 g≤K) (caps:∀i,D.d 1 (c i)≤C)
    (closed:∀x∈Q,∀h:F,(List.ofFn (fun i => u x i*(Ev A f h (spelling (w i))*c i))).prod=1)
    (terminal:T→G) (base anchor:G) (word:List T) (marks:List Bool) (seen:G×ℕ→Prop)
    (visited:∀p≤word.length,seen (visit terminal base word marks p))
    (lo hi:Fin r→ℕ) (ordered:∀i,lo i≤hi i) (bound:∀i,hi i≤word.length)
    (h:F) (y:X) (hy:y∈Q)
    (start:∀i,(visit terminal base word marks (hi i)).1=
      anchor*partialProduct (fun j => Ev A f h (spelling (w j))*gaps c (u y) j) i.val)
    (finish:∀i,(visit terminal base word marks (lo (finRotate r i))).1=
      (anchor*partialProduct (fun j => Ev A f h (spelling (w j))*gaps c (u y) j) i.val)*(Ev A f h (spelling (w i))*c i)) :
    ∃arcs:List ((G×ℕ)×(G×ℕ)),arcs.length=r ∧
      (∀e∈arcs,seen e.1 ∧ seen e.2 ∧ D.d e.1.1 e.2.1≤(r-1)*K+C) ∧
      (∑i,(intervalMass marks (lo i) (hi i):ℤ))=(arcs.map displacement).sum := by
  obtain ⟨x,hx,tr⟩ := tracked_reference tf m wp vc A f (rowsOf c u) Q gen w
  obtain ⟨s,t,φ,path,rotate,loc⟩ := vertices A f (allEv_injective tf m wp A f prep) w c u Q x y tr hy (closed x hx)
  exact marked_word_arcs D left terminal base word marks seen visited lo hi ordered bound s t (finRotate r) rotate direction
    (fun v => anchor*Ev A f h (φ v)) (fun i => rowsOf c u i y) c
    (fun i => (start i).trans (loc h anchor i).1) (fun i => (finish i).trans (loc h anchor i).2) K C caps
    (shared_distance A f (rowsOf c u) Q w x y tr hy pool screen D left K near s t path)

#print axioms arc_witness
end WNPlane.EvaluationProduct
