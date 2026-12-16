import WNBranchMarkedTree
import WNMarkedWalkSpelling

/-! A signed arc estimate for every occurrence of one fixed marked
grammar gives the marked polygon law for all actual ordinary Cayley
walks in the same metric. All bounds precede the choice of the walk. -/
namespace WellNestedWordProblem.OrderedBranch.Marked
open WellNestedMCFG WellNestedWordProblem.Geometry WellNestedWordProblem.EndpointArcs MullerSchupp.Layers WellNestedWordProblem.MarkedShorteningTree
attribute [local instance] WNPlane.projectInstance
variable {T N G:Type} [Group G]

theorem polygon_of_occurrences (e:T→G) (Γ:Grammar (T×Bool) N) (wn:Γ.WellNested)
    (lang:∀w:List (T×Bool),w∈Γ.language ↔ MullerSchupp.GrammarDifferences.read e (w.map Prod.fst)=1)
    (D:Distance G) (k B:ℕ)
    (arcs:∀(base:G) (word:List (T×Bool)) (seen:G×ℕ→Prop),
      (∀i≤word.length,seen (visit (fun v:T×Bool => e v.1) base word (word.map Prod.snd) i)) →
      ∀o:Occurrence Γ word,∃chords:List ((G×ℕ)×(G×ℕ)),chords.length≤k ∧
        (∀c∈chords,seen c.1 ∧ seen c.2 ∧ D.d c.1.1 c.2.1≤B) ∧
        ((MCFG.value weight o.tuple.flatten:ℕ):ℤ)=(chords.map displacement).sum) :
    ∃a b:ℕ,MarkedPolygonLaw (Edge e) D a b k B := by
  classical
  let rs := Γ.rules_finite.toFinset
  let localCount (p:Rule (T×Bool) N) := MCFG.value weight (terminals p.terms)
  let a := rs.sup localCount
  let b := rs.sup (fun p => p.body.length)
  have own (p) (hp:p∈Γ.rules) : localCount p≤a := Finset.le_sup (f:=localCount) (Γ.rules_finite.mem_toFinset.mpr hp)
  have fan (p) (hp:p∈Γ.rules) : p.body.length≤b := Finset.le_sup (f:=fun p => p.body.length) (Γ.rules_finite.mem_toFinset.mpr hp)
  refine ⟨a,b,?_⟩
  intro x total seen path
  obtain ⟨word,closed,weightEq,visited⟩ := spell_loop e seen x total path
  obtain ⟨t,massEq,every⟩ := accepted wn weight a b own fan word ((lang word).mpr closed)
  refine ⟨t,massEq.trans weightEq,?_⟩
  intro u under
  obtain ⟨o,mu⟩ := every u under
  obtain ⟨cs,sz,witness,eq⟩ := arcs x word seen visited o
  exact ⟨cs,sz,witness,0,by rw [mu]; simpa using eq⟩

#print axioms polygon_of_occurrences
end WellNestedWordProblem.OrderedBranch.Marked
