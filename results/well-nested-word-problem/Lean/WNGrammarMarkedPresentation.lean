import WNGrammarOccurrenceArcs
import WNGrammarPolygonLaw
import WNExchangeTorsionFinite

/-! From the actual well-nested word problem to one uniform marked
electric presentation. The two unresolved algebraic hypotheses appear
explicitly; no geometric or interpolation conclusion is assumed. -/
namespace WellNestedWordProblem.Classification
open WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.OrderedBranch WellNestedWordProblem.EndpointArcs
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem marked_presentation (m:MullerSchupp.CenterGeometry.Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (finite:VirtualCentralizer.FiniteAction G)
    (fg:∀g:G,MullerSchupp.ParentCosets.InfiniteOrder g→(ShortCoset.commensuratorSubgroup g).FG) :
    ∃(J Z:Type) (frame:Relative.Axes G J Z) (P:Relative.Presentation frame) (a b k B:ℕ),
      P.ordinary=m.letters.map ev ∧ Itineraries.SoundReps frame P ∧ Powers.BigPowers frame.gen ∧
      MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (Electric.metric m P) a b k B := by
  classical
  let _ := finite_of_list m.letters m.all
  let terminal (t:T×Bool) := ev t.1
  obtain ⟨n,Γ,wn,accept⟩ := inverse_letters wp (Prod.fst : T×Bool→T) (fun t => (t,false)) (fun _ => rfl)
  have lang (w:List (T×Bool)) : w∈Γ.language ↔ read ev (w.map Prod.fst)=1 := by rw [accept]; rfl
  have unit (w:List (T×Bool)) (ok:w∈Γ.language) : (w.map terminal).prod=1 := by
    have eq := (lang w).mp ok
    rw [ShortCoset.read_eval,List.map_map] at eq; exact eq
  obtain ⟨J,Z,frame,P,k,K,C,ordinary,sound,big,witness⟩ := GrammarScreens.grammar_arcs wn terminal unit
    WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite m wp finite fg
  obtain ⟨a,b,polygon⟩ := Marked.polygon_of_occurrences ev Γ wn lang (Electric.metric m P) k ((k-1)*K+C) (by
    intro base w seen visited o
    obtain ⟨bound,arcs⟩ := witness o.name o.outer o.context
    have pos := o.reconstruct
    rw [←pos] at visited
    obtain ⟨cs,sz,use,eq⟩ := Literal.actual_arcs wn terminal Prod.snd o.context o.tuple o.derives
      (unit _ (accepts o.context _ o.derives)) _ _ _ (arcs _ o.derives) base seen visited
    refine ⟨cs,sz.le.trans bound,fun e he => ?_,eq⟩
    obtain ⟨x,y,dist⟩ := use e he
    exact ⟨x,y,dist.trans (Nat.add_le_add_right (Nat.mul_le_mul_right K (Nat.sub_le_sub_right bound 1)) C)⟩)
  exact ⟨J,Z,frame,P,a,b,k,_,ordinary,sound,big,polygon⟩

#print axioms marked_presentation
end WellNestedWordProblem.Classification
