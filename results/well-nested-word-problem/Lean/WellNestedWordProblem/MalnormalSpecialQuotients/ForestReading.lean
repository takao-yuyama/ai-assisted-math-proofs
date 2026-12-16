import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Group.Basic

/-! Every group-valued edge labelling of a forest with inverse
labels on opposite darts integrates to a vertex potential. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ForestReading
open SimpleGraph
noncomputable section
variable {V K:Type} [Group K] {G:SimpleGraph V}

structure Voltage (G:SimpleGraph V) (K:Type) [Group K] where
  label:∀{u v},G.Adj u v→K
  reverse:∀{u v} (e:G.Adj u v),label e.symm=(label e)⁻¹

variable (r:Voltage G K)
def read {u v:V}:G.Walk u v→K
  | .nil=>1
  | .cons e p=>read p*r.label e

theorem read_concat {u v w:V} (p:G.Walk u v) (e:G.Adj v w):
    read r (p.concat e)=r.label e*read r p:=by
  induction p with
  | nil=>simp [SimpleGraph.Walk.concat,read]
  | cons h p ih=>simpa [SimpleGraph.Walk.concat,read,mul_assoc] using congrArg (·*r.label h) (ih e)

def base (G:SimpleGraph V) (x:V):V:=(G.connectedComponentMk x).out

theorem base_reaches (x:V):G.Reachable (base G x) x:=
  ConnectedComponent.exact ((G.connectedComponentMk x).out_eq)

def atRoot (u v:V):K:=by
  classical
  exact if h:G.Reachable u v then read r h.exists_isPath.choose else 1

theorem toward (forest:G.IsAcyclic) (u:V) {v w:V} (e:G.Adj v w) (h:G.Reachable u v):
    atRoot r u w=r.label e*atRoot r u v:=by
  classical
  let h':=h.trans e.reachable
  let p:=h.exists_isPath.choose
  let q:=h'.exists_isPath.choose
  have hp:p.IsPath:=h.exists_isPath.choose_spec
  have hq:q.IsPath:=h'.exists_isPath.choose_spec
  simp only [atRoot,dite_eq_left h,dite_eq_left h']
  change read r q=r.label e*read r p
  by_cases vq:v∈q.support
  · rw [forest.path_concat hp hq e vq,read_concat]
  · have wp:=forest.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq e vq
    have ep:=forest.path_concat hq hp e.symm wp
    rw [ep,read_concat,show r.label e.symm=(r.label e)⁻¹ from r.reverse e,mul_inv_cancel_left]

def potential (x:V):K:=atRoot r (base G x) x

theorem edge (forest:G.IsAcyclic) {u v:V} (e:G.Adj u v):potential r v=r.label e*potential r u:=by
  have b:base G u=base G v:=congrArg (fun c:G.ConnectedComponent=>c.out) (ConnectedComponent.sound e.reachable)
  unfold potential
  rw [←b]
  exact toward r forest _ e (base_reaches _)

#print axioms edge
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ForestReading

